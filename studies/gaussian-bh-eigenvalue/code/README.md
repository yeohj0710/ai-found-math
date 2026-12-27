# Finite checks for the eigenvalue bound

Run from this directory with Python 3.10 or later.

```text
python check.py
```

The program uses only the standard library and runs on one core in under a minute. No compiled step or external data is needed. The finite grids are specified in the code. It checks the telescoping formula (9), the Gaussian generator calculation before (12), the displaced density calculation in (23), the lifted covariance and the square completions (27) and (28) in exact rational arithmetic. The analytic proof does not rely on these checks.

## Expected output

```text
Lower-bound identities 324
Gaussian identities 162
Telescoping intervals 2560
All finite checks passed.
```

## Paper build

From the study folder, use Typst with New Computer Modern, New Computer Modern Math and static Pretendard fonts available. The supplied copies were built with the Typst 0.15.2 Python package.

```text
typst compile --input lang=en paper/paper.typ paper/Gaussian-BH-Eigenvalue-EN-HJ-Yeo.pdf
typst compile --input lang=ko paper/paper.typ paper/Gaussian-BH-Eigenvalue-KO-HJ-Yeo.pdf
```
