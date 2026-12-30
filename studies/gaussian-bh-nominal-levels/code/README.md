# Finite Gaussian BH bounds

Run these commands in the code directory with Python 3.11 or later and NumPy. The tested versions were Python 3.13 and NumPy 2.5.4. No compilation, network access, random sampling or external data are needed. Keep Python assertions enabled.

```
python -B check.py
```

Expected output is `Verified 16 rows lower and upper`. Allow several minutes on a single core. The lower calculation is slow and can take over one minute. For independent runs of either side use

```
python -B check.py lower
python -B check.py upper
```

Always run through check.py. It selects the integration widths used in the proof, validates the common constants and tests exact agreement with bounds.csv.

The CSV row (m,c,d,b,u,v,A,B) specifies m tests, c tails, q=1/d, b repeated alternatives, loading u/100 and alternative mean v/1000. The lower bound on the worst FDR is q times A divided by 10,000,000. The upper bound is B divided by 1,000,000. Section 4 of the paper justifies all rounding and integer ranges.

- normal.py encloses normal densities, probabilities and quantiles with integer arithmetic.
- lower.py encloses conditional rank probabilities and integrates a common factor.
- upper.py bounds the two integrals and the maximum over the correlation in (4). NumPy arrays use signed 64-bit integer arithmetic.

The finite numerical theorem depends on these computations. The integral inequalities hold independently of the numerical code.
