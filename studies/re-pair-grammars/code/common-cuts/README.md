# Common cuts in Re-Pair and BPE

In this repository the programs described here are in `code/common-cuts` and the manuscript is in `paper/common-cuts`. Run `python -B check_cuts.py` inside `code/common-cuts`. Paths below refer to the original layout with one manuscript per study.

The proof in the paper is analytic. This finite check tests the counting steps on selected histories and does not certify the asymptotic claims.

## Command

Run in this directory with Python 3.10 or newer. Use the standard library and keep assertions enabled. No compilation, input files or downloads are needed.

```text
python -B check_cuts.py
```

The program runs in one process and prints counters. A successful run exits with code zero. It took under a minute on one core with Python 3.14.2.

## What the program tests

- Build shared binary grammars with separate start rules. Inputs include equal words, rational weights, unary words and a word repeated both alone and after an extra letter. Lists of increasing prefixes force several successive losses of common cuts in the same variable.
- Execute both maximum-score rules with left-to-right substitution. Some inputs prescribe a sequence of ties. The program verifies maximality before every step.
- Locate cubes by descent in the original expansion and record the join, period range and rounded offset using rational arithmetic. Check that no record names two different symbols.
- Intersect the surviving cut sets of all copies of each variable at every stage. Assign final cuts by descent with the two neighboring cuts. Test the number of pieces removed in a phase and the uniform intervals inside a special single step.
- Project every merge of a grouped phase back to the start of that phase. Check the common word and central offset. Compute all sites sharing no token with a successful site. Compare their total weight with twice the score drop and check each interior charge. For the low range use the separate bound in Section 8.

The phase grouping uses the first score of each regular phase as its upper endpoint and splits at a score ratio exceeding the chosen tolerance. The proof only requires the ratio bound for those phases. The check also varies the number of initial singleton phases. Some test grammars are larger than the minimum. The structural claims being tested hold for any such grammar.

## Reference run

Python 3.14.2 produced 80 histories, 1,307 steps, 3,551 cube records, 1,228 schedules and 23,520 assigned cuts. Interior counts included 432 regular charges, 72 low-score charges and 1,134 cuts in special steps. Seeded test cases can vary across Python versions.
