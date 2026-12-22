# Checks for "Size and depth in bidirectional copying"

Python 3.13, standard library only. Do not use `-O`, since the checks rely on `assert`. A check passes when it ends without an error. Times are from a laptop. No check takes over a minute.

## checks-1

Programs written by the AI model that found the proof. Run them inside `checks-1`.

| Command | Time | What it tests |
|---|---|---|
| `python -B -X utf8 demo.py` | 1 s | Example: a rotation word of length 4,096 and the partitions built for several step limits. They need not be the smallest. |
| `python -B -X utf8 contour.py` | 12 s | The permutation of Section 3 on all 438,665 valid partitions through length 7 |
| `python -B -X utf8 check_balance.py` | 7 s | One layer (Sections 5 to 7) on 46,653 permutations |
| `python -B -X utf8 check_phase.py` | 3 s | Phase ranks and equal factors (Sections 12 to 14) |
| `python -B -X utf8 check_rules.py` | 4 s | Reversed and periodic rules (Sections 15 and 16) |
| `python -B -X utf8 check_entropy_line.py` | 2 s | The line inequality (Sections 10 and 11) |
| `python -B -X utf8 check_budget.py` | 1 s | The full construction with a step limit, 240 cases |

`balance.py` is a module used by the others.

## checks-2

Programs written separately by the second AI model, from the definitions. Run them inside `checks-2`.

| Command | Time | What it tests |
|---|---|---|
| `python -B -X utf8 own_check.py` | 17 s | Sections 3 to 7 on random schemes, the five-phrase word, equal factors, the line inequality and the code |
| `python -B -X utf8 shortcut_check.py` | 50 s | Layers in which the shortcuts of Section 7 are needed. It stops by itself after 50 s, so its counts depend on the computer. |

These are finite tests. The proof does not depend on them.
