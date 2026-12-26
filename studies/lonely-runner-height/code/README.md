# Verification of the height bounds

Run in a fresh copy of this directory. Keep assertions enabled in Python and C++. The verification is deterministic and uses one CPU thread per computation. No network access, SAT solver, linear optimization library or Python packages are required. Python 3.10 or later and a C++17 compiler suffice. Allow a minute on a typical laptop, possibly longer on a slower CPU. The compiled check of the finite population interval is the longest step. All other steps are short.

## Commands

With MSVC, use an x64 Native Tools command prompt.

~~~text
python -B audit_height.py
python -B free_check.py
python -B check_boxes.py
cd finite
cl /nologo /O2 /EHsc /std:c++17 /utf-8 scan.cpp /Fe:scan.exe
python -B verify.py
~~~

With GCC on Linux or macOS, use the following commands.

~~~sh
python3 -B audit_height.py
python3 -B free_check.py
python3 -B below_check.py
python3 -B check_boxes.py
cd finite
g++ -O3 -std=c++17 scan.cpp -o scan
python3 -B verify.py
~~~

Do not use -DNDEBUG, Python -O or PYTHONOPTIMIZE. Build the executable from the supplied source. The data directory must be writable only for compiler outputs. A run passes if each command exits with status zero and the counts below agree.

## Dependencies of the proofs

* The all-population theorem uses the short-offset, small-cap and prime-distribution calculations of Ren specified in the paper. This package checks the extensions, not the whole of Ren's work.
* audit_height.py replays ray96half.rup, completes and checks the weights in packing.txt, and evaluates the arithmetic inequalities. Expect 477 initial clauses, 327 inferences, 2,211,840 capacities and 17,094 equalities. The final ratio is 360012800/362270733 before the count error.
* free_check.py checks the additional parity and free-prime bounds. It imports audit_height.py. The ratio is 89088/89375. The two final strict margins are 114727/112500000 and 453577/112500000.
* below_check.py checks the arithmetic for Theorem 3, the shifted residue possibilities and all 65,536 local assignments after fixing the hypothesis. Of those, 784 satisfy the low conditions, and none pass all five inverse tests. This is a cross-check of the hand proof.
* check_boxes.py checks two separate local implications in box75.jsonl and box91.jsonl. These strengthen individual implications outside the original interval. The global bounds do not require them.
* Inside finite, proofs.py validates 63 implications in rays.txt against rays.rup. It reconstructs every premise, checks unit propagation, then checks 655 integer certificates in weights.txt. The least strict margin is 107. arithmetic.py checks the two intermediate ranges with rational comparisons.
* scan.cpp, coarse.h, early.h and extra.h exhaust the population interval from 5,000 to 20,000,000. verify.py checks the remaining cases by calling the executable again and matching all 27 blocks that use integer certificates. Expect 2,440,353 blocks and 19,995,001 populations. The final line begins with PASS.
* The calculations depend on the reductions proved in the paper. They do not check the analytic proofs, theorems about primes or claims of priority.

## Data conventions

Each row in finite/rays.txt lists K, s, z, m, the guard bit mask and the possible multipliers. A proof section in finite/rays.rup starts with row and its zero-based row number and ends with end. A premise is a list of signed integers. An inference lists its literals, a zero, and one-based indices of earlier clauses to propagate. The final clause is empty. The separate ray96half.rup has the same inference convention without section markers and uses different variable offsets. Each JSONL file starts with the interval endpoints, the upper bound on c/x and the index list. Subsequent lines contain a clause and its justification, with zero-based references.

In weights.txt a bound record gives the two population limits, the missing speed under test and caps for each prime. The offsets are measured from twice the lower population. The prices are pairs of center and price. Each rule is a zero-based prime index, row number, root and price. Row number -1 uses two previously established speeds. Records are checked in their written order. The checker never treats a previous exclusion from a different block as available.

The first line of packing.txt gives the bin count, first nonzero bin index and scale. Remaining rows give a divisor of Q followed by seven integer weights. The verifier checks all entries, including those reconstructed from the stated completion rule. Different line endings can change the informational hashes printed by the checkers without changing the arithmetic.
