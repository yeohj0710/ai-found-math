"""Download the benchmark files used by the verifier. They belong to the authors of
arXiv:2611.17682 and are not redistributed here. Standard library only."""
import hashlib
from pathlib import Path
from urllib.request import urlopen

BASE = "https://raw.githubusercontent.com/andrealbrechtl/agent-heuristics-jobshop-supplement/f0a84fe5eaea6a27357d4c413298cf57bf278818/3_fjspt/"
FILES = {
    "instances/MKT01.json": "584be865f819067cca1571c9db7be4414ffee1ba8939edf44ff7b14f9e69425e",
    "instances/MKT02.json": "863e07099bf1d6f6b2b27e399ba4a2e5e03f3dd86cf0c623b577423e2294785f",
    "instances/MKT04.json": "eff351759858fd486a8ecd022d9b4527639a15ca25f1c5252d2eb0e9caf44827",
    "solutions/MKT01.sol": "3112aff112240dec602b50dbf79a5b3b88509cfd099288fccbe3a79fd9c4b904",
    "solutions/MKT02.sol": "174be0d59c10ad8f486520368ec4b0eafa4e991c545aa66f58d150b8c02e120f",
}
here = Path(__file__).resolve().parent
for path, digest in FILES.items():
    target = here / path.split("/")[-1]
    if not target.exists():
        data = urlopen(BASE + path, timeout=60).read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit("unexpected content: " + path)
        target.write_bytes(data)
    if hashlib.sha256(target.read_bytes()).hexdigest() != digest:
        raise SystemExit("unexpected content: " + target.name)
    print("ok", target.name)
