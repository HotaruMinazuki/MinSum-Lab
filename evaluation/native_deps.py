"""Fetch pinned public Windows x64 build inputs into an isolated directory."""
import argparse
import hashlib
import io
import tarfile
import time
import zipfile
from pathlib import Path

import requests
import zstandard

channel = "https://conda.anaconda.org/conda-forge/win-64/"
packages = {
    "rocksdb-9.8.4-hf5a8a1e_1.conda": "8ce45393b3a5fc3e9b116c4032f098b13cee5ea307aab618cfae0a7bab992cd1",
    "gflags-2.2.2-he0c23c2_1005.conda": "4f3c7a4c1ed660737fe4a8d73cbb1770d10bc0fc64ad6391dfa9667fbc898664",
    "libzlib-1.3.1-h2466b09_2.conda": "ba945c6493449bed0e6e29883c4943817f7c79cbff52b83360f7b341277c6402",
    "lz4-c-1.10.0-h6a83c73_2.conda": "6824e36be0f95ae516dc36dddd18f69cbad0e4e07906fcb10a5f26a8dc471903",
    "snappy-1.2.1-h500f7fa_1.conda": "29753b51803c0396c3cb56e4f11e68c968a2f43b71b648634bef1f9193f9e78b",
    "zstd-1.5.7-hbeecb71_2.conda": "bc64864377d809b904e877a98d0584f43836c9f2ef27d3d2a1421fa6eae7ca04",
    "bzip2-1.0.8-h2466b09_7.conda": "35a5dad92e88fdd7fc405e864ec239486f4f31eec229e31686e61a140a8e573b",
}
lmdb = "https://files.pythonhosted.org/packages/1f/80/24a4064047b1c98ac73c0ad806f16bcd2d800c2eb460d6e6c2961034b8a1/lmdb-3.0.0.tar.gz"
lmdb_hash = "06dda0723545e14d56ac7dcd6f582d9922c2ed5e16f1c3f8d0e670a96ec2ee65"


def fetch(url, digest, out):
    if out.exists():
        if hashlib.sha256(out.read_bytes()).hexdigest()!=digest:
            raise ValueError("existing archive differs from pin: "+out.name)
        return
    for attempt in range(4):
        try:
            r=requests.get(url,timeout=75)
            r.raise_for_status()
            if hashlib.sha256(r.content).hexdigest()!=digest:
                raise ValueError("archive differs from pin: "+out.name)
            with out.open("xb") as f:
                f.write(r.content)
            print("verified",out.name,len(r.content),flush=True)
            return
        except requests.RequestException:
            if attempt==3:
                raise
            time.sleep(1+attempt)


def save(file, folder, member, archive):
    if not file.is_relative_to(folder.resolve()):
        raise ValueError("unexpected extraction path")
    file.parent.mkdir(exist_ok=True,parents=True)
    content=archive.extractfile(member).read()
    if file.exists():
        if content!=file.read_bytes():
            raise ValueError("conflict at "+str(file))
    else:
        with file.open("xb") as f:
            f.write(content)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("destination",type=Path)
    args=parser.parse_args()
    kit=args.destination.resolve()
    paths=kit/"pkgs"
    paths.mkdir(parents=True,exist_ok=True)
    path=paths/"lmdb-3.0.0.tar.gz"
    fetch(lmdb,lmdb_hash,path)
    with tarfile.open(path,mode="r:gz") as tar:
        for member in tar:
            name=member.name
            if name.startswith("lmdb-3.0.0/lib/") and member.isfile() and (name.endswith("/lmdb.h") or name.endswith("/mdb.c") or
                    name.endswith("/midl.c") or name.endswith("/midl.h")):
                file=kit/"lmdb"/Path(name).name
                save(file.resolve(),kit,member,tar)
                print("source",name)
    for name,digest in packages.items():
        package=paths/name
        fetch(channel+name,digest,package)
        with zipfile.ZipFile(package) as z:
            stream,=[n for n in z.namelist() if n.startswith("pkg-") and n.endswith(".tar.zst")]
            with z.open(stream) as raw, zstandard.ZstdDecompressor().stream_reader(raw) as src:
                with tarfile.open(fileobj=src,mode="r|") as tar:
                    for member in tar:
                        path=member.name
                        if not member.isfile() or not path.startswith("Library/"):
                            continue
                        if path.endswith(".dll") or path.endswith(".lib") or path.endswith("/rocksdb/c.h"):
                            file=(kit/path[8:]).resolve()
                            save(file,kit,member,tar)
                            print(file.name)


if __name__=="__main__":
    main()
