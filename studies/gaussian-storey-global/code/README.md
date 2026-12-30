# Brackets for the right-tail constant

Use Python 3.10 or newer with assertions enabled. Standard library only, single process, no compiled extensions to build. The examples take less than a minute on the test machine. In this directory run

```sh
python -B check.py
python -B check.py show
```

The first command compares the computed integer rows with brackets.csv. Expected output is `Matched 4 game brackets.` The second prints the rows. The five fields are the cap in percent, lower and upper values of v in millionths and lower and upper values of C in hundred-thousandths. The finite choices of weights are witnesses, with no optimality claim. The theorem is independent of the illustration.

## Bounds

The calculation uses the monotonicity and endpoint arguments of Section 8. The upper calculation fixes a distribution of correlations and brackets the output on each x interval from its endpoints. The lower calculation fixes a distribution of x values and uses the smaller endpoint value of each conditional probability on every correlation interval. The minimum over intervals bounds the payoff from below. The assigned value at correlation one dominates the left limit. The conversion from v to C reverses the two endpoints.

In normal.py the density constant uses the identity π = 16 arctan(1/5) − 4 arctan(1/239), obtained by the tangent addition rule, with alternating series and integer square roots. The exponential series is used on [0, 9] at working scale 10^74. For arguments up to 41 the omitted terms of the alternating series have error at most 41^221/221!. The same bound times the interval length holds after integration. Each lost unit in the recurrence propagates through later terms with total factor at most exp(41), by the factorial denominators. The accumulated error of 221 steps, the integrated divisions and the rounding of the density constant leave the direct grid results within two units at scale 10^26. For nonnegative arguments the normal upper tail Q is convex with second derivative x φ(x), bounded on each grid cell by the right argument times the left density. Linear interpolation over width h therefore overestimates Q by at most that bound times h²/8. Above 9 use monotonicity and below zero use reflection. Quantile comparisons are made with direct series bounds. All divisions and square roots used in the two estimates are rounded outward.
