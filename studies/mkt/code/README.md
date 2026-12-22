# Three two-vehicle scheduling certificates

The objective is lexicographic. First minimize makespan, then minimize loaded trips among schedules attaining that time. Empty movements do not count as loaded trips.

| File | Makespan | Loaded trips | Witness |
| --- | ---: | ---: | --- |
| MKT01 | 173 | 35 | MKT01.sol |
| MKT02 | 124 | 19 | MKT02-19.sol |
| MKT04 | 236 | 62 | MKT04.sol |

## Reproduction

Extract this directory without altering line endings in JSON files. Use a terminal in the extracted directory. Python 3.9 or later is sufficient for the makespans and the last two trip minima.

    python -B verify.py

Expect VERIFIED OPTIMUM for MKT04, MKT02, MKT01 in that order. Select one with e.g. python -B verify.py 2. The two numerical exclusions printed for MKT01 have different domains. At horizon 172 all routes are tested. The supplementary 173 exclusion in this step concerns only schedules using 33 trips.

For the remaining MKT01 claim that even 34 trips cannot suffice at 173, compile the C++17 source before running trips.py. With GCC or Clang use

    g++ -std=c++17 -O2 trips.cpp -o trips
    python -B trips.py

With an x64 Visual Studio developer shell use

    cl /nologo /std:c++17 /EHsc /O2 trips.cpp
    python -B trips.py

The Python driver builds all ten restricted cases from the original JSON and handles endpoint exclusions. It pipes only the distinct final pair problem for case 5 to the compiled verifier. Running trips.cpp on its own does not verify the certificate. Expect 73,193,334 visits and the final minimum of 35. No search uses a time limit. Read MKT-EN-HJ-Yeo.pdf for the proof and the stopping depths. MKT-EN-HJ-Yeo.tex is the manuscript source.

## Provenance

A. Albrecht, E. M. Frazzon, L. C. Coelho and B. Vieira, arXiv:2611.17682, section 6.4, Table 8.
https://arxiv.org/pdf/2611.17682#page=15
https://github.com/andrealbrechtl/agent-heuristics-jobshop-supplement/tree/main/3_fjspt

The three JSON inputs are from instances/. MKT01.sol and MKT02.sol are the authors' schedules from solutions/. MKT02.sol is included for comparison and uses 20 trips. MKT02-19.sol and MKT04.sol are the new schedules. The verifier reads all four files and checks every operation, vehicle movement, job order and makespan. The four witnesses also pass the independent check_fjspt.py distributed with the source study. All numerical conclusions depend on the exact inputs in this archive. The table's report of 122 for MKT02 cannot hold under these inputs and rules. The underlying reason for the discrepancy is unknown.

Research draft. No priority claim or external peer review.


## Inputs not included

The benchmark inputs and the two published schedules belong to the authors of arXiv:2611.17682. Run `python fetch_inputs.py` first. It downloads them from the authors' repository at a fixed commit and checks SHA-256.
