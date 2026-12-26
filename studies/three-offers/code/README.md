# Checking the 80% guarantee for three offers

Run the following commands in this directory with Python 3.10 or later. These three programs use only the standard library. They were tested with Python 3.13. Keep assertions enabled. No compilation or data download is needed.

```sh
python -B verify.py
python -B crosscheck.py
python -B examples.py
```

- **Proof calculation.** `verify.py` expands equation (7) in the seven regions from Section 4 and checks every coefficient sign needed in Section 5 with integers. Its last line must read `All seven cones verified with integers.` The proof uses this finite calculation. A cone here means a region given by one of the seven nonnegative linear substitutions.
- **Independent arithmetic.** `crosscheck.py` evaluates the nine pairs in the table of Section 3 with rational arithmetic. It checks the inverse substitutions, reconstructs all 3,528 degree-six coefficients by differences and checks the signs again. It uses the same seven regions as the paper.
- **Tests.** `examples.py` tests sharpness, ties, unequal continuation values and several other edge cases. It checks 220 multisets and 160 additional rational triples. The examples alone cannot prove the theorem.

All three programs should terminate normally. Compare their output with the same-named text files in [expected](expected/). Each took less than two seconds on the test machine.

## Separate review by Claude Opus 5.6

These two optional scripts are reproduced as supplied by the reviewer. They do not enter the proof. The symbolic check uses SymPy. The search uses NumPy and SciPy. The tested versions were SymPy 1.14.0, NumPy 2.5.4 and SciPy 1.18.1.

```sh
python -m pip install sympy numpy scipy
cd review
python -B check_certificate.py
python -B search_minimum.py
```

Check the output of `check_certificate.py` for seven rows marked `True` and the line beginning `certificate True`. The final random coverage check is a diagnostic. The paper proves the coverage of all regions. The symbolic check took about eight seconds on the test machine.

`search_minimum.py` spends about 50 seconds looking for a counterexample. It finishes the current optimization before it stops. The number of starts and the smallest observed ratio depend on timing and numerical libraries. The count in the review records the reviewer's run. A search result is never a proof.

## Typesetting

The two self-contained TeX sources in `paper/` include the references. Run XeLaTeX twice on each file, or use Tectonic. For the Korean paper, put the static Pretendard Regular, SemiBold, Bold and ExtraBold OTF files beside its source with their original names, for example `Pretendard-Regular.otf`. The font files are available from [Pretendard](https://github.com/orioncactus/pretendard). The PDF embeds subsets.
