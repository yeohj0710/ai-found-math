# Exponent calculation

From the code directory run these commands using Python 3.10 or newer. Use the standard library with assertions enabled. There is no compilation or network access. Both commands take under one minute.

```sh
python -B check.py
python -B check.py show
```

The first compares the exact fractions with rates.csv and prints `Matched 10 exponent vectors.` The second prints the CSV to standard output. Columns are powers of w, H, X and the current cutoff lambda, in that order. For example, the row for one higher cutoff contributes H^4/X per cell because the two square roots of lambda cancel. A factor of two in a cutoff changes only the constant.

The independent arithmetic check omits integer rounding of the block length and number of shifts. The proof handles rounding by working at sufficiently large L. The script checks exponent identities, including the scaled shift and the two costs determining the block length. It does not verify probabilities, constants or the proof. No result depends on computer calculations.
