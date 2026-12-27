# Gaussian BH for finite families

`check.py` evaluates the one-factor signal scores in Section 7 for 36 configurations. It checks the signal-only crossing and the rank bound at selected integer ranks. These examples omit the null scores.

`coefficients.csv` tabulates the analytic factor multiplying q in (3), without the asymptotic error, and compares it with (1) divided by q. The real-valued parameter log_m_scale replaces log(m) in the continuous quantile formulas, with D equal to its cube. The entries are neither simulated FDRs nor certified finite-sample lower bounds. Bisection uses the log normal tail, evaluated by erfc below 12 and a truncated Mills expansion above. The CSV test allows an absolute rounding tolerance of 2e-7.

## Commands

Use Python 3.10 or later with its standard library. Run these commands from this directory with assertions enabled. No compilation, downloads, parallel workers or slow steps are needed.

```text
python -B check.py
python -B check.py --table
```

The first command compares with the included CSV. The second prints a new table to standard output. The proof does not depend on either command.

## Typesetting

The source uses Typst 0.15.1 with the built-in Libertinus Serif and New Computer Modern Math fonts and static Pretendard Regular, Medium, SemiBold, Bold and ExtraBold. Put these five Pretendard files in a directory called `fonts` alongside `code` and `paper` for the following optional rebuild, or substitute the directory containing those static fonts. Run from the study root. The PDFs use PDF 2.0 and store document metadata in XMP.

```text
typst compile --pdf-standard 2.0 --ignore-system-fonts --font-path fonts -j 1 paper/Gaussian-BH-for-Finite-Families-EN-HJ-Yeo.typ
typst compile --pdf-standard 2.0 --ignore-system-fonts --font-path fonts -j 1 paper/Gaussian-BH-for-Finite-Families-KO-HJ-Yeo.typ
```
