"""Download the benchmark files used by the verifier. They belong to the authors of
arXiv:2611.17682 and are not redistributed here. Standard library only."""
import hashlib
from pathlib import Path
from urllib.request import urlopen

BASE = "https://raw.githubusercontent.com/andrealbrechtl/agent-heuristics-jobshop-supplement/f0a84fe5eaea6a27357d4c413298cf57bf278818/3_fjspt/"
FILES = {
    "instances/MKT05.json": "84f7a72ef609f13d329ac62cdf3da3d09e0c8ef2cf1b746eacf27a4e51223ed8",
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
