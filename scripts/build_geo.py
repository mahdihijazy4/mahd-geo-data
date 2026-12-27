#!/usr/bin/env python3
"""
Builds a static global hierarchy dataset:
  - countries.json
  - govs/{CC}.json
  - districts/{CC}.json
  - towns/{CC}/{govCode}.json

Sources:
  1. GeoNames official dumps (countryInfo, admin1CodesASCII, admin2Codes, allCountries.zip, alternateNamesV2.zip)
  2. Wikidata SPARQL & OpenStreetMap Overpass enrichment for Arab countries (starting with LB).
"""

import difflib
import io
import json
import math
import os
import re
import sys
import time
import urllib.parse
import urllib.request
import zipfile
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TMP_DIR = ROOT / ".tmp_geo"

GEONAMES_BASE = "https://download.geonames.org/export/dump"

ARAB_COUNTRIES = {
    "LB", "SY", "PS", "JO", "IQ", "EG", "SA", "AE", "KW", "QA", "BH",
    "OM", "YE", "SD", "LY", "TN", "DZ", "MA", "MR", "SO", "DJ", "KM",
}

KEEP_ALT_LANGS = {
    "ar", "en", "fr", "es", "de", "pt", "it", "tr", "ru", "zh", "hi",
    "fa", "ur", "id", "ms", "nl", "pl", "uk", "el", "ja", "ko",
}

ALLOWED_TOWN_FCODES = {
    "PPL", "PPLA", "PPLA2", "PPLA3", "PPLA4", "PPLA5", "PPLC",
}

COUNTRY_AR_OVERRIDES = {
    "LB": "لبنان", "SY": "سوريا", "PS": "فلسطين", "JO": "الأردن", "IQ": "العراق",
    "EG": "مصر", "SA": "السعودية", "AE": "الإمارات", "KW": "الكويت", "QA": "قطر",
    "BH": "البحرين", "OM": "عُمان", "YE": "اليمن", "SD": "السودان", "LY": "ليبيا",
    "TN": "تونس", "DZ": "الجزائر", "MA": "المغرب", "MR": "موريتانيا", "SO": "الصومال",
    "DJ": "جيبوتي", "KM": "جزر القمر", "TR": "تركيا", "US": "الولايات المتحدة",
    "CA": "كندا", "GB": "المملكة المتحدة", "FR": "فرنسا", "DE": "ألمانيا",
    "AU": "أستراليا", "BR": "البرازيل", "SE": "السويد", "NL": "هولندا",
    "BE": "بلجيكا", "ES": "إسبانيا", "IT": "إيطاليا", "CH": "سويسرا",
    "AT": "النمسا", "GR": "اليونان", "CY": "قبرص", "CN": "الصين", "IN": "الهند",
    "JP": "اليابان", "KR": "كوريا الجنوبية", "RU": "روسيا",
}

ARABIC_RE = re.compile(r"[\u0600-\u06FF]")
NON_WORD_RE = re.compile(r"[^\w\u0600-\u06FF]+", re.UNICODE)


def norm_text(s: str) -> str:
    if not s:
        return ""
    s = s.strip().lower()
    s = re.sub(r"[أإآ]", "ا", s)
    s = s.replace("ة", "ه").replace("ى", "ي")
    s = re.sub(r"[\u064B-\u065F\u0670]", "", s)
    s = NON_WORD_RE.sub(" ", s).strip()
    return s


def strip_al(s: str) -> str:
    return " ".join(w[2:] if len(w) > 3 and w.startswith("ال") else w for w in s.split())


def haversine_km(lat1: float, lng1: float, lat2: float, lng2: float) -> float:
    r = 6371.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lng2 - lng1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.atan2(math.sqrt(a), math.sqrt(1 - a))


def download_file(url: str, dest: Path) -> Path:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists() and dest.stat().st_size > 0:
        print(f"Using cached {dest.name}")
        return dest
    print(f"Downloading {url} ...")
    req = urllib.request.Request(url, headers={"User-Agent": "MAHDGeoBuilder/1.0"})
    with urllib.request.urlopen(req, timeout=180) as resp, open(dest, "wb") as f:
        while True:
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            f.write(chunk)
    print(f"Downloaded {dest.name} ({dest.stat().st_size / (1024 * 1024):.2f} MB)")
    return dest


def fetch_json_post(url: str, data: bytes, headers: dict, timeout: int = 30):
    req = urllib.request.Request(url, data=data, headers=headers, method="POST")
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_wikidata_towns_for_country(cc: str) -> list[dict]:
    """Fetches settlements with Arabic/English labels and coords for a country from Wikidata."""
    sparql = f"""
    SELECT ?town ?ar ?en ?coord ?geoId WHERE {{
      ?town wdt:P17 ?country .
      ?country wdt:P297 "{cc}" .
      ?town wdt:P625 ?coord .
      {{ ?town wdt:P31/wdt:P279* wd:Q486972 . }} UNION {{ ?town wdt:P31/wdt:P279* wd:Q15284 . }}
      OPTIONAL {{ ?town wdt:P1566 ?geoId }}
      OPTIONAL {{ ?town rdfs:label ?ar FILTER(LANG(?ar)="ar") }}
      OPTIONAL {{ ?town rdfs:label ?en FILTER(LANG(?en)="en") }}
    }}
    LIMIT 10000
    """
    url = "https://query.wikidata.org/sparql"
    body = urllib.parse.urlencode({"format": "json", "query": sparql}).encode("utf-8")
    headers = {
        "Content-Type": "application/x-www-form-urlencoded",
        "Accept": "application/sparql-results+json",
        "User-Agent": "MAHDGeoBuilder/1.0 (https://baldate.com; contact@baldate.com)",
    }
    for attempt in range(3):
        try:
            res = fetch_json_post(url, body, headers, timeout=45)
            out = []
            for row in res.get("results", {}).get("bindings", []):
                wkt = row.get("coord", {}).get("value", "")
                m = re.match(r"Point\(([-\d.]+)\s+([-\d.]+)\)", wkt)
                if not m:
                    continue
                lng, lat = float(m.group(1)), float(m.group(2))
                ar = row.get("ar", {}).get("value", "").strip()
                en = row.get("en", {}).get("value", "").strip()
                if not (ar or en):
                    continue
                if re.match(r"^(ثانوية|مدرسة|جامعة|مستشفى|مطار|ملعب|نهر|جبل|مرفأ|متحف|دير|كنيسة|مسجد|جامع)\s", ar):
                    continue
                qid = row.get("town", {}).get("value", "").split("/")[-1]
                geo_id = int(row["geoId"]["value"]) if row.get("geoId", {}).get("value", "").isdigit() else 0
                out.append({"qid": qid, "geoId": geo_id, "ar": ar, "en": en, "lat": lat, "lng": lng})
            return out
        except Exception as exc:
            print(f"  [Wikidata {cc} attempt {attempt+1}] {exc}")
            time.sleep(3 * (attempt + 1))
    return []


def fetch_overpass_towns_for_country(cc: str) -> list[dict]:
    """Fetches place=city|town|village|hamlet nodes from Overpass API for a country."""
    ql = f"""
    [out:json][timeout:60];
    area["ISO3166-1"="{cc}"][admin_level=2]->.searchArea;
    node["place"~"^(city|town|village|hamlet)$"](area.searchArea);
    out body;
    """
    url = "https://overpass-api.de/api/interpreter"
    body = urllib.parse.urlencode({"data": ql}).encode("utf-8")
    headers = {
        "Content-Type": "application/x-www-form-urlencoded",
        "User-Agent": "MAHDGeoBuilder/1.0 (https://baldate.com)",
    }
    for attempt in range(2):
        try:
            res = fetch_json_post(url, body, headers, timeout=65)
            out = []
            for el in res.get("elements", []):
                tags = el.get("tags", {})
                lat, lng = el.get("lat"), el.get("lon")
                if lat is None or lng is None:
                    continue
                ar = (tags.get("name:ar") or "").strip()
                en = (tags.get("name:en") or tags.get("int_name") or "").strip()
                local = (tags.get("name") or "").strip()
                if not ar and ARABIC_RE.search(local):
                    ar = local
                if not en and local and not ARABIC_RE.search(local):
                    en = local
                if not (ar or en or local):
                    continue
                out.append({"ar": ar, "en": en, "local": local, "lat": float(lat), "lng": float(lng)})
            return out
        except Exception as exc:
            print(f"  [Overpass {cc} attempt {attempt+1}] {exc}")
            time.sleep(4)
    return []


def main():
    test_cc = None
    if len(sys.argv) > 2 and sys.argv[1] == "--country":
        test_cc = sys.argv[2].upper().strip()

    TMP_DIR.mkdir(parents=True, exist_ok=True)
    ci_path = download_file(f"{GEONAMES_BASE}/countryInfo.txt", TMP_DIR / "countryInfo.txt")
    a1_path = download_file(f"{GEONAMES_BASE}/admin1CodesASCII.txt", TMP_DIR / "admin1CodesASCII.txt")
    a2_path = download_file(f"{GEONAMES_BASE}/admin2Codes.txt", TMP_DIR / "admin2Codes.txt")
    if test_cc:
        places_zip_path = download_file(f"{GEONAMES_BASE}/{test_cc}.zip", TMP_DIR / f"{test_cc}.zip")
    else:
        places_zip_path = download_file(f"{GEONAMES_BASE}/allCountries.zip", TMP_DIR / "allCountries.zip")
    alt_zip_path = download_file(f"{GEONAMES_BASE}/alternateNamesV2.zip", TMP_DIR / "alternateNamesV2.zip")

    # 1. Countries
    countries = {}
    needed_ids = set()
    with open(ci_path, "r", encoding="utf-8") as f:
        for line in f:
            if not line or line.startswith("#"):
                continue
            cols = line.rstrip("\n").split("\t")
            if len(cols) < 17:
                continue
            cc = cols[0].strip().upper()
            if test_cc and cc != test_cc:
                continue
            name_en = cols[4].strip()
            gid = int(cols[16]) if cols[16].strip().isdigit() else 0
            if not cc or not name_en:
                continue
            countries[cc] = {
                "id": cc,
                "geonameId": gid,
                "countryCode": cc,
                "nameEn": name_en,
                "name": COUNTRY_AR_OVERRIDES.get(cc, name_en),
            }
            if gid:
                needed_ids.add(gid)

    # 2. Admin1 (Governorates)
    govs_by_cc = defaultdict(dict)  # cc -> code1 -> dict
    gov_id_to_key = {}
    with open(a1_path, "r", encoding="utf-8") as f:
        for line in f:
            cols = line.rstrip("\n").split("\t")
            if len(cols) < 4:
                continue
            key, name_local, name_ascii, gid_str = cols[0], cols[1].strip(), cols[2].strip(), cols[3].strip()
            if "." not in key:
                continue
            cc, code1 = key.split(".", 1)
            if cc not in countries:
                continue
            gid = int(gid_str) if gid_str.isdigit() else 0
            govs_by_cc[cc][code1] = {
                "id": str(gid or code1),
                "geonameId": gid,
                "countryCode": cc,
                "code": code1,
                "name": name_local or name_ascii,
                "nameEn": name_ascii or name_local,
                "lat": None,
                "lng": None,
            }
            if gid:
                needed_ids.add(gid)
                gov_id_to_key[gid] = (cc, code1)

    # 3. Admin2 (Districts)
    dists_by_gov = defaultdict(dict)  # (cc, code1) -> code2 -> dict
    dist_id_to_key = {}
    with open(a2_path, "r", encoding="utf-8") as f:
        for line in f:
            cols = line.rstrip("\n").split("\t")
            if len(cols) < 4:
                continue
            parts = cols[0].split(".")
            if len(parts) != 3:
                continue
            cc, code1, code2 = parts
            if cc not in countries:
                continue
            name_local, name_ascii, gid_str = cols[1].strip(), cols[2].strip(), cols[3].strip()
            gid = int(gid_str) if gid_str.isdigit() else 0
            dists_by_gov[(cc, code1)][code2] = {
                "id": str(gid or code2),
                "geonameId": gid,
                "countryCode": cc,
                "code": code2,
                "name": name_local or name_ascii,
                "nameEn": name_ascii or name_local,
                "lat": None,
                "lng": None,
            }
            if gid:
                needed_ids.add(gid)
                dist_id_to_key[gid] = (cc, code1, code2)

    # 4. Stream GeoNames places zip
    raw_towns = []
    txt_name = f"{test_cc}.txt" if test_cc else "allCountries.txt"
    print(f"Streaming {places_zip_path.name} ({txt_name}) ...")
    with zipfile.ZipFile(places_zip_path, "r") as zf:
        with zf.open(txt_name) as raw_f:
            for line in io.TextIOWrapper(raw_f, encoding="utf-8", errors="replace"):
                cols = line.rstrip("\n").split("\t")
                if len(cols) < 15:
                    continue
                gid = int(cols[0]) if cols[0].isdigit() else 0
                if not gid:
                    continue
                fclass = cols[6]
                fcode = cols[7]
                cc = cols[8].strip().upper()
                if cc not in countries:
                    continue
                lat = float(cols[4])
                lng = float(cols[5])

                if gid in gov_id_to_key:
                    gcc, gcode1 = gov_id_to_key[gid]
                    govs_by_cc[gcc][gcode1]["lat"] = lat
                    govs_by_cc[gcc][gcode1]["lng"] = lng
                    continue
                if gid in dist_id_to_key:
                    dcc, dcode1, dcode2 = dist_id_to_key[gid]
                    dists_by_gov[(dcc, dcode1)][dcode2]["lat"] = lat
                    dists_by_gov[(dcc, dcode1)][dcode2]["lng"] = lng
                    continue

                if fclass != "P" or fcode not in ALLOWED_TOWN_FCODES:
                    continue

                name_local = cols[1].strip()
                name_ascii = cols[2].strip() or name_local
                alt_csv = cols[3].strip()
                a1 = cols[10].strip()
                a2 = cols[11].strip()
                pop = int(cols[14]) if cols[14].isdigit() else 0

                needed_ids.add(gid)
                raw_towns.append({
                    "g": gid,
                    "cc": cc,
                    "a1": a1,
                    "a2": a2,
                    "name": name_local,
                    "en": name_ascii,
                    "alt_csv": alt_csv,
                    "la": round(lat, 5),
                    "ln": round(lng, 5),
                    "pop": pop,
                })

    print(f"Collected {len(raw_towns)} populated places across {len(countries)} countries.")

    # 5. Stream alternateNamesV2.zip for needed_ids
    alt_ar = {}
    alt_en = {}
    alt_all = defaultdict(list)
    print("Streaming alternateNamesV2.zip ...")
    with zipfile.ZipFile(alt_zip_path, "r") as zf:
        with zf.open("alternateNamesV2.txt") as raw_f:
            for line in io.TextIOWrapper(raw_f, encoding="utf-8", errors="replace"):
                cols = line.rstrip("\n").split("\t")
                if len(cols) < 5:
                    continue
                gid = int(cols[1]) if cols[1].isdigit() else 0
                if gid not in needed_ids:
                    continue
                lang = cols[2].strip().lower()
                val = cols[3].strip()
                is_pref = cols[4].strip() == "1"
                if not val or lang in {"link", "post", "wkdt", "iata", "icao", "faac", "abbr"}:
                    continue
                if lang == "ar":
                    if is_pref or gid not in alt_ar:
                        alt_ar[gid] = val
                elif lang == "en":
                    if is_pref or gid not in alt_en:
                        alt_en[gid] = val
                if lang in KEEP_ALT_LANGS or is_pref:
                    lst = alt_all[gid]
                    if val not in lst and len(lst) < 12:
                        lst.append(val)

    # Apply Arabic/English names to Countries, Govs, Districts
    for cc, cobj in countries.items():
        gid = cobj["geonameId"]
        if cc not in COUNTRY_AR_OVERRIDES and gid in alt_ar:
            cobj["name"] = alt_ar[gid]
        if gid in alt_en:
            cobj["nameEn"] = alt_en[gid]

    for cc, gov_map in govs_by_cc.items():
        for code1, gobj in gov_map.items():
            gid = gobj["geonameId"]
            if cc in ARAB_COUNTRIES and gid in alt_ar:
                gobj["name"] = alt_ar[gid]
            if gid in alt_en:
                gobj["nameEn"] = alt_en[gid]

    for (cc, code1), dist_map in dists_by_gov.items():
        for code2, dobj in dist_map.items():
            gid = dobj["geonameId"]
            if cc in ARAB_COUNTRIES and gid in alt_ar:
                dobj["name"] = alt_ar[gid]
            if gid in alt_en:
                dobj["nameEn"] = alt_en[gid]

    # Deduplicate duplicate Admin2 districts within the same (cc, govCode)
    DIST_STOP_RE = re.compile(
        r"\b(caza de|caza du|caza|district|county|municipality|province of|province|region|prefecture|rayon|jaras|komune|kommune)\b",
        re.IGNORECASE,
    )

    def norm_dist_en(s: str) -> str:
        s = DIST_STOP_RE.sub(" ", (s or "").lower())
        s = re.sub(r"[^a-z0-9]+", "", s)
        return s

    dist_code_remap = {}  # (cc, code1, old_code2) -> canonical_code2
    for (cc, code1), dist_map in dists_by_gov.items():
        if len(dist_map) < 2:
            continue
        codes_sorted = sorted(
            dist_map.keys(),
            key=lambda c2: (
                0 if ARABIC_RE.search(dist_map[c2]["name"]) else 1,
                dist_map[c2]["geonameId"] or 9_999_999_999,
            ),
        )
        kept = []
        for c2 in codes_sorted:
            cand = dist_map[c2]
            c_en = norm_dist_en(cand["nameEn"] or cand["name"])
            c_ar = norm_text(cand["name"])
            merged_into = None
            for k_code in kept:
                k = dist_map[k_code]
                k_en = norm_dist_en(k["nameEn"] or k["name"])
                k_ar = norm_text(k["name"])
                if c_ar and k_ar and c_ar == k_ar:
                    merged_into = k_code
                    break
                if c_en and k_en:
                    if c_en == k_en:
                        merged_into = k_code
                        break
                    sim = difflib.SequenceMatcher(None, c_en, k_en).ratio()
                    if cand["lat"] is not None and k["lat"] is not None:
                        dkm = haversine_km(cand["lat"], cand["lng"], k["lat"], k["lng"])
                        if (sim >= 0.68 and dkm <= 25.0) or (sim >= 0.84):
                            merged_into = k_code
                            break
                    elif sim >= 0.85:
                        merged_into = k_code
                        break
            if merged_into:
                dist_code_remap[(cc, code1, c2)] = merged_into
            else:
                kept.append(c2)
        for c2 in list(dist_map.keys()):
            if (cc, code1, c2) in dist_code_remap:
                del dist_map[c2]

    # Helper to find nearest Admin1/Admin2 when codes are missing
    def find_nearest_gov(cc: str, lat: float, lng: float) -> str:
        best_code, best_d = "_direct", 1e9
        for c1, g in govs_by_cc.get(cc, {}).items():
            if g["lat"] is None or g["lng"] is None:
                continue
            d = haversine_km(lat, lng, g["lat"], g["lng"])
            if d < best_d:
                best_d = d
                best_code = c1
        return best_code

    def find_nearest_dist(cc: str, code1: str, lat: float, lng: float) -> str:
        dmap = dists_by_gov.get((cc, code1), {})
        if not dmap:
            return "_direct"
        best_code, best_d = "_direct", 1e9
        for c2, d_obj in dmap.items():
            if d_obj["lat"] is None or d_obj["lng"] is None:
                continue
            dist_km = haversine_km(lat, lng, d_obj["lat"], d_obj["lng"])
            if dist_km < best_d:
                best_d = dist_km
                best_code = c2
        return best_code

    # 6. Bucket & deduplicate towns into (cc, govCode, distCode) using spatial grid (< 1.5 km merge)
    towns_bucket = defaultdict(lambda: defaultdict(list))  # (cc, govCode) -> distCode -> [towns]
    spatial_grid = defaultdict(list)  # (cc, govCode, lat_bin, lng_bin) -> [(distCode, item)]
    gid_index = {}

    def add_or_merge_town(cc: str, gov_code: str, dist_code: str, cand: dict):
        lat, lng = cand["la"], cand["ln"]
        lat_bin, lng_bin = int(math.floor(lat * 50)), int(math.floor(lng * 50))
        cand_norms = {strip_al(norm_text(x)) for x in ([cand["n"], cand["e"]] + cand.get("a", [])) if x}
        cand_norms.discard("")
        cand_is_ar = bool(ARABIC_RE.search(cand["n"]))

        match_item = None
        for dlat in (-1, 0, 1):
            for dlng in (-1, 0, 1):
                for existing_dist, existing in spatial_grid.get((cc, gov_code, lat_bin + dlat, lng_bin + dlng), []):
                    dist_km = haversine_km(lat, lng, existing["la"], existing["ln"])
                    if dist_km > 2.5:
                        continue
                    ex_norms = {strip_al(norm_text(x)) for x in ([existing["n"], existing["e"]] + existing.get("a", [])) if x}
                    ex_norms.discard("")
                    ex_is_ar = bool(ARABIC_RE.search(existing["n"]))
                    same_name = bool(cand_norms & ex_norms)
                    substr_name = any(
                        (len(cn) >= 4 and len(en) >= 4 and (cn in en or en in cn))
                        for cn in cand_norms
                        for en in ex_norms
                    )
                    ar_latin_pair = (cc in ARAB_COUNTRIES) and (cand_is_ar != ex_is_ar) and (dist_km < 1.5)
                    very_close = dist_km < 0.8
                    if same_name or substr_name or ar_latin_pair or very_close:
                        match_item = existing
                        break
                if match_item:
                    break
            if match_item:
                break

        if match_item:
            # Prefer Arabic primary name in Arab countries; keep English name in 'e'
            if cc in ARAB_COUNTRIES:
                if cand_is_ar and not ARABIC_RE.search(match_item["n"]):
                    match_item["n"] = cand["n"]
                if cand["e"] and not ARABIC_RE.search(cand["e"]) and (not match_item["e"] or ARABIC_RE.search(match_item["e"])):
                    match_item["e"] = cand["e"]
            else:
                if cand["e"] and not match_item["e"]:
                    match_item["e"] = cand["e"]
            if cand.get("q") and not match_item.get("q"):
                match_item["q"] = cand["q"]
            for al in [cand["n"], cand["e"]] + cand.get("a", []):
                if al and al not in match_item["a"] and len(match_item["a"]) < 12:
                    match_item["a"].append(al)
            return

        towns_bucket[(cc, gov_code)][dist_code].append(cand)
        spatial_grid[(cc, gov_code, lat_bin, lng_bin)].append((dist_code, cand))

    for t in raw_towns:
        gid = t["g"]
        cc = t["cc"]
        a1 = t["a1"]
        a2 = t["a2"]
        if a1 not in govs_by_cc.get(cc, {}):
            a1 = find_nearest_gov(cc, t["la"], t["ln"])
        dmap = dists_by_gov.get((cc, a1), {})
        if (cc, a1, a2) in dist_code_remap:
            a2 = dist_code_remap[(cc, a1, a2)]
        if dmap:
            if a2 not in dmap:
                a2 = find_nearest_dist(cc, a1, t["la"], t["ln"])
        else:
            a2 = "_direct"

        ar_name = alt_ar.get(gid, "")
        en_name = alt_en.get(gid, t["en"])
        primary_name = ar_name if (cc in ARAB_COUNTRIES and ar_name) else (t["name"] or en_name)

        aliases = []
        for cand_str in [primary_name, ar_name, en_name, t["name"]] + alt_all.get(gid, []):
            c = cand_str.strip()
            if c and c not in aliases and len(aliases) < 12:
                aliases.append(c)
        if len(aliases) < 6 and t["alt_csv"]:
            for cand_str in t["alt_csv"].split(","):
                c = cand_str.strip()
                if c and c not in aliases and len(aliases) < 12:
                    aliases.append(c)

        item = {
            "g": gid,
            "n": primary_name,
            "e": en_name,
            "la": t["la"],
            "ln": t["ln"],
            "a": aliases,
        }
        gid_index[gid] = item
        add_or_merge_town(cc, a1, a2, item)

    # 7. Enrich Arab countries from Wikidata + Overpass (LB + Arab world)
    arab_targets = [test_cc] if (test_cc and test_cc in ARAB_COUNTRIES) else sorted(ARAB_COUNTRIES)
    for cc in arab_targets:
        if cc not in countries:
            continue
        print(f"Enriching {cc} from Wikidata & Overpass ...")
        wd_rows = fetch_wikidata_towns_for_country(cc)
        for row in wd_rows:
            if row["geoId"] and row["geoId"] in gid_index:
                existing = gid_index[row["geoId"]]
                if row["ar"] and not ARABIC_RE.search(existing["n"]):
                    existing["n"] = row["ar"]
                if row["ar"] and row["ar"] not in existing["a"]:
                    existing["a"].insert(0, row["ar"])
                if row["en"] and (not existing["e"] or ARABIC_RE.search(existing["e"])):
                    existing["e"] = row["en"]
                if row["qid"]:
                    existing["q"] = row["qid"]
                continue

            name = row["ar"] or row["en"]
            gov_code = find_nearest_gov(cc, row["lat"], row["lng"])
            dist_code = find_nearest_dist(cc, gov_code, row["lat"], row["lng"])
            aliases = [x for x in [name, row["ar"], row["en"]] if x]
            add_or_merge_town(cc, gov_code, dist_code, {
                "g": row["geoId"] or (abs(hash(f"{cc}:{row['qid']}")) % 2_000_000_000 + 100_000_000),
                "q": row["qid"],
                "n": name,
                "e": row["en"] or name,
                "la": round(row["lat"], 5),
                "ln": round(row["lng"], 5),
                "a": list(dict.fromkeys(aliases)),
            })

        # Overpass for priority Levant/Arab countries
        if cc in {"LB", "PS", "JO", "SY", "IQ", "EG"}:
            osm_rows = fetch_overpass_towns_for_country(cc)
            for row in osm_rows:
                name = row["ar"] or row["local"] or row["en"]
                gov_code = find_nearest_gov(cc, row["lat"], row["lng"])
                dist_code = find_nearest_dist(cc, gov_code, row["lat"], row["lng"])
                aliases = [x for x in [name, row["ar"], row["en"], row["local"]] if x]
                add_or_merge_town(cc, gov_code, dist_code, {
                    "g": abs(hash(f"osm:{cc}:{name}:{row['lat']}:{row['lng']}")) % 2_000_000_000 + 500_000_000,
                    "n": name,
                    "e": row["en"] or name,
                    "la": round(row["lat"], 5),
                    "ln": round(row["lng"], 5),
                    "a": list(dict.fromkeys(aliases)),
                })

    # 8. Write static JSON files (excluding dissolved/empty countries)
    DISSOLVED_CODES = {"CS", "AN", "YU"}
    active_countries = {}
    for cc, cobj in countries.items():
        if cc in DISSOLVED_CODES:
            continue
        has_towns = any(
            len(d_map) > 0
            for (t_cc, _), d_map in towns_bucket.items()
            if t_cc == cc
        )
        if not has_towns:
            continue
        active_countries[cc] = cobj

    countries_list = sorted(active_countries.values(), key=lambda x: x["name"])
    with open(ROOT / "countries.json", "w", encoding="utf-8") as f:
        json.dump(countries_list, f, ensure_ascii=False, separators=(",", ":"))

    (ROOT / "govs").mkdir(exist_ok=True)
    (ROOT / "districts").mkdir(exist_ok=True)
    (ROOT / "towns").mkdir(exist_ok=True)

    total_files = 1
    for cc in sorted(active_countries.keys()):
        gov_list = []
        for c1, g in govs_by_cc.get(cc, {}).items():
            gov_list.append({
                "id": g["id"],
                "geonameId": g["geonameId"],
                "countryCode": cc,
                "code": c1,
                "name": g["name"],
                "nameEn": g["nameEn"],
            })
        if not gov_list and towns_bucket.get((cc, "_direct")):
            gov_list.append({
                "id": str(active_countries[cc]["geonameId"] or cc),
                "geonameId": active_countries[cc]["geonameId"],
                "countryCode": cc,
                "code": "_direct",
                "name": active_countries[cc]["name"],
                "nameEn": active_countries[cc]["nameEn"],
                "isDirectFallback": True,
            })
        gov_list.sort(key=lambda x: x["name"])
        with open(ROOT / "govs" / f"{cc}.json", "w", encoding="utf-8") as f:
            json.dump(gov_list, f, ensure_ascii=False, separators=(",", ":"))
        total_files += 1

        dist_out = {}
        for g in gov_list:
            c1 = g["code"]
            dlist = []
            for c2, d in dists_by_gov.get((cc, c1), {}).items():
                dlist.append({
                    "id": d["id"],
                    "geonameId": d["geonameId"],
                    "countryCode": cc,
                    "code": c2,
                    "name": d["name"],
                    "nameEn": d["nameEn"],
                })
            dlist.sort(key=lambda x: x["name"])
            if dlist:
                dist_out[c1] = dlist
        with open(ROOT / "districts" / f"{cc}.json", "w", encoding="utf-8") as f:
            json.dump(dist_out, f, ensure_ascii=False, separators=(",", ":"))
        total_files += 1

        cc_town_dir = ROOT / "towns" / cc
        cc_town_dir.mkdir(parents=True, exist_ok=True)
        for g_code in list(govs_by_cc.get(cc, {}).keys()) + ["_direct"]:
            d_map = towns_bucket.get((cc, g_code))
            if not d_map:
                continue
            for d_code in d_map:
                d_map[d_code].sort(key=lambda x: x["n"])
            out_file = cc_town_dir / f"{g_code}.json"
            with open(out_file, "w", encoding="utf-8") as f:
                json.dump(d_map, f, ensure_ascii=False, separators=(",", ":"))
            size_mb = out_file.stat().st_size / (1024 * 1024)
            if size_mb > 20:
                print(f"WARNING: {out_file} is {size_mb:.2f} MB (>20 MB)")
            total_files += 1

    print(f"Done! Generated {total_files} JSON files.")


if __name__ == "__main__":
    main()
