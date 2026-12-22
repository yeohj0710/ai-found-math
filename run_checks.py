"""Run the checks that come with the studies.

python run_checks.py [study ...] [--slow] [--jobs N]

Works on temporary copies, so the repository stays unchanged. The scheduling
studies (mkt, mkt05) download their inputs from the original authors.
"""
import argparse
import concurrent.futures as cf
import gzip
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from importlib.util import find_spec
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def compiler():
    for name in (os.environ.get("CXX"), "c++", "g++", "clang++", "cl"):
        if name and shutil.which(name):
            return name


def steps(check, folder):
    """Commands for one check, or the name of a missing tool."""
    kind, name, *args = check[1:]
    exe = str(folder / "check.exe")
    if kind.startswith("python"):
        if (kind == "python*" or name == "lp.py") and not (find_spec("numpy") and find_spec("scipy")):
            return "NumPy and SciPy"
        return [[sys.executable, "-B", name, *args]]
    if kind == "node":
        return [["node", name]] if shutil.which("node") else "Node.js"
    if kind in ("c++", "c++py"):
        if kind == "c++py":
            exe = str(folder / (Path(name).stem + (".exe" if os.name == "nt" else "")))
        cxx = compiler()
        if not cxx:
            return "a C++17 compiler"
        if Path(cxx).stem.lower() == "cl":
            build = [cxx, "/nologo", "/O2", "/fp:precise", "/EHsc", "/std:c++17", name, "/Fe:" + exe]
        else:
            build = [cxx, "-O3", "-std=c++17", name, "-o", exe]
        return [build, [exe] if kind == "c++" else [sys.executable, "-B", args[0]]]
    if kind == "rust":
        if not shutil.which("rustc"):
            return "rustc"
        return [["rustc", "-O", name, "-o", exe], [sys.executable, "-B", args[0], exe] if args else [exe]]
    raise ValueError(kind)


def run(study, check, base):
    folder = base / study / check[0]
    label = f"{study}: {' '.join(check[2:])}"
    todo = steps(check, folder)
    if isinstance(todo, str):
        return "SKIP", label, "needs " + todo, 0
    env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env["PYTHONUTF8"] = "1"
    start = time.time()
    for command in todo:
        done = subprocess.run(command, cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if done.returncode:
            return "FAIL", label, done.stdout.decode("utf-8", "replace")[-1500:], time.time() - start
    return "ok", label, "", time.time() - start


def run_study(study, slow, base):
    shutil.copytree(ROOT / "studies" / study["id"] / "code", base / study["id"] / "code")
    for packed in (base / study["id"]).rglob("*.txt.gz"):
        with gzip.open(packed) as src, open(packed.with_suffix(""), "wb") as dst:
            shutil.copyfileobj(src, dst)
    return [run(study["id"], c, base) for c in study["checks"] + (study["slow_checks"] if slow else [])]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("study", nargs="*")
    ap.add_argument("--slow", action="store_true")
    ap.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    args = ap.parse_args()
    studies = json.loads((ROOT / "studies.json").read_text(encoding="utf-8"))
    unknown = set(args.study) - {s["id"] for s in studies}
    if unknown:
        ap.error("unknown study: " + ", ".join(sorted(unknown)))
    chosen = [s for s in studies if not args.study or s["id"] in args.study]
    count = {"ok": 0, "FAIL": 0, "SKIP": 0}
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp, cf.ThreadPoolExecutor(args.jobs) as pool:
        for job in cf.as_completed([pool.submit(run_study, s, args.slow, Path(tmp)) for s in chosen]):
            for state, label, note, seconds in job.result():
                count[state] += 1
                print(f"{state:4} {seconds:6.1f}s  {label}" + (f"\n     {note}" if note else ""), flush=True)
    print(f"\n{count['ok']} passed, {count['FAIL']} failed, {count['SKIP']} skipped")
    if not args.slow and any(s["slow_checks"] for s in chosen):
        print("Longer checks exist for these studies. Add --slow to run them.")
    sys.exit(bool(count["FAIL"]))


if __name__ == "__main__":
    main()
