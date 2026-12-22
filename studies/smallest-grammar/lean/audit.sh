#!/bin/bash
# fresh build, axioms, independent replay by leanchecker (two halves side by side), hashes
cd "$(dirname "$0")"; export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=3
date > build.txt; lake build --log-level=error >> build.txt 2>&1; echo "build exit $?" >> build.txt; date >> build.txt
lake env lean Ax.lean > ax.txt 2>&1; echo "ax exit $?" >> ax.txt
mods=($(ls Grammar/*.lean | sed 's/\.lean$//;s#/#.#')); n=${#mods[@]}
half() { local i m=(); for ((i=$1;i<n;i+=2)); do m+=("${mods[$i]}"); done
  { date; echo "modules: ${m[*]}"; lake env leanchecker "${m[@]}"; echo "leanchecker exit $?"; date; } > replay$1.txt 2>&1; }
half 0 & half 1 & wait
sha256sum Grammar/*.lean Grammar.lean > sha.txt; echo done > finished.txt
