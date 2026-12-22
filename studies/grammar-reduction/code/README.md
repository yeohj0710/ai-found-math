# Checks for "Run-length grammars and unary outputs"

Python 3.13, standard library only. Do not use `-O`, since the checks rely on `assert`. A check passes when it ends without an error. Times are from a laptop. No check takes over a minute.

## checks-1

Programs written by the AI model that found the proof. Run them inside `checks-1`.

| Command | Time | What it tests |
|---|---|---|
| `python -B -X utf8 check_periods.py` | 1 s | Periodic prefixes and required run lengths (Sections 5 to 7) on 548 graphs |
| `python -B -X utf8 check_marks.py` | 1 s | The lists of Sections 8 to 10 on 485 bands |
| `python -B -X utf8 check_groups.py` | 1 s | The path cover of Section 12, 1,490 cases, 1,454 with the exact optimum |
| `python -B -X utf8 check_generator.py` | 5 s | The full construction: 1,060 outputs decoded, plus ten with the constants of the paper |
| `python -B -X utf8 check_cover.py` | 3 s | Another version of the cover that picks single names |
| `python -B -X utf8 check_reduction.py` | 11 s | Another version of the construction, 2,406 outputs decoded |
| `python -B -X utf8 check_short.py` | 33 s | The first case at the end of Section 17: 746 short pieces, 405 of them ending at a cut that was not prepared |

`generator.py`, `group_cover.py`, `overlap.py` and `reduction.py` are modules. The second AI model found that `generator.py` stopped with an assertion in the case that `check_short.py` tests. It repaired `Selected.take` and wrote `check_short.py`. The other checks never reached that case.

## checks-2

Programs written separately by the second AI model, from the definitions. Run them inside `checks-2`. The first two stop by themselves after 45 s, so their counts depend on the computer. The third takes about 22 s.

| Command | What it tests |
|---|---|
| `python -B -X utf8 own_check.py partition` | Density and locality of the partitions (Section 3) |
| `python -B -X utf8 own_check.py periods` | Counts of run lengths (Sections 5 to 7) |
| `python -B -X utf8 own_check.py cover` | The path cover (Section 12) |

They do not reimplement the full construction. These are finite tests. The proof does not depend on them.
