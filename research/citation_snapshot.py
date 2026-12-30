"""Capture bibliographic metadata only. Academic indexes can disagree and lag."""
from datetime import datetime,timezone
from pathlib import Path
from urllib.parse import quote
import argparse
import json
import time

import requests

SEEDS=[
    "10.1145/3672614",
    "10.1137/1.9781611976465.135",
    "10.48550/arXiv.2011.02615",
    "10.48550/arXiv.1407.3008",
]
OA="https://api.openalex.org/works"
SS="https://api.semanticscholar.org/graph/v1/paper"
UA={"User-Agent":"AcademicCitationMetadata/1.0 (noncommercial bibliographic research)"}

def collect():
    log=[]
    def fetch(url,**params):
        try:
            x=requests.get(url,timeout=(6,22),headers=UA,params=params)
            log.append({"url":x.url,"status":x.status_code})
            if x.ok:
                return x.json()
        except (requests.RequestException,ValueError) as err:
            log.append(dict(url=url,error=type(err).__name__))
        return {}

    def oa_entry(item):
        return {k:item.get(k) for k in ("id","title","publication_date","doi","cited_by_count")}
    def ss_entry(item):
        return {k:item.get(k) for k in ("paperId","title","year","externalIds","citationCount")}

    found={}
    oa={}
    ss={}
    for doi in SEEDS:
        entry=fetch(OA+"/https://doi.org/"+doi)
        if not entry.get("id"):
            continue
        small=oa_entry(entry)
        found[doi]=small
        ident=small["id"].split("/")[-1]
        if ident not in oa:
            citing=fetch(OA,filter=f"cites:{ident}",**{"per-page":100})
            oa[ident]=dict(index_total=citing.get("meta",{}).get("count"),
                           records=[oa_entry(x) for x in citing.get("results",[])])
    for doi in SEEDS[:2]:
        entry=fetch(SS+"/DOI:"+doi,fields="title,year,externalIds,citationCount,citations.title,citations.year,citations.externalIds")
        if entry.get("paperId"):
            ss[doi]=dict(source=ss_entry(entry),records=[ss_entry(t) for t in entry.get("citations",[])])
        time.sleep(1.2)
    return dict(retrieved_utc=datetime.now(timezone.utc).isoformat(),seed_openalex=found,
                openalex=oa,semantic_scholar=ss,requests=log)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--output",type=Path,default=Path(__file__).with_name("citations.json"))
    output=ap.parse_args().output
    report=collect()
    if output.exists():
        raise FileExistsError(output)
    output.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n",encoding="utf8")
    print("HTTP status",[(r.get("status",r.get("error"))) for r in report["requests"]])
    for src,rows in report["openalex"].items():
        print("OpenAlex",src,rows["index_total"],len(rows["records"]))
    for src,rows in report["semantic_scholar"].items():
        print("Semantic Scholar",src,rows["source"]["citationCount"],len(rows["records"]))
