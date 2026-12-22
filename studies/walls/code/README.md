# How many squares must lie nearly parallel to the box?

H. J. Yeo, College of Pharmacy, Yonsei University. 21 December 2026. AI-assisted preprint, no external peer review.

[Nine-page proof](../paper/BoundaryTilts-EN-HJ-Yeo.pdf) | [LaTeX](../paper/BoundaryTilts-EN-HJ-Yeo.tex) | [Arithmetic checks](verify_walls.py)

## Ten pieces

In a unit square, a three-by-three grid with one cell replaced by two half-size pieces gives ten squares with total side length three. Can arbitrary rotations beat three? We rule out some possible improvements. The general question remains open here.

Measure each piece's tilt from the closest axis of the box, between 0 and 45 degrees. Sort from smallest to largest. Write $q(\theta)=\sin\theta\cos\theta$. To beat three, **all four** tests must pass.

| Tilt rank | Exact condition | Angle cutoff, rounded |
| --- | --- | ---: |
| 1 | $q(\theta_1)<7/36$ | 11.443° |
| 2 | $q(\theta_2)<6/25$ | 14.343° |
| 3 | $q(\theta_3)<5/16$ | 19.341° |
| 4 | $q(\theta_4)<40/89$ | 32.005° |

For example, ten squares each tilted at least 12 degrees cannot beat three. Each piece can have its own size and orientation. These are necessary conditions only. They give no obstruction when nine pieces are parallel to the box. See the [one-tilt results](../../ten-squares/README.md) for that case.

The proof measures the area filled along the four walls. A piece standing on a vertex fills little of a thin strip. One piece can reach two adjacent walls, but only four pieces can contain one of four specified corner points in their interiors.

## Larger packings

Suppose $k^2+1$ squares in a unit square have total side length greater than $k$. For integers $k\ge4$ and $0\le m\le k$, Theorem 2 gives

$$
q(\theta_{m+1})<\frac{k^2+5-2m}{2(2k-m)^2}.
$$

For any fixed $c>1/2$, Theorem 3 gives at least $(4-2/c)k-O_c(1)$ distinct pieces within $c/k^2$ of a wall with $q<c/k$ as $k$ grows. For $c=1$ this gives $2k-O(1)$ pieces. A separate explicit estimate guarantees at least one such piece for every $k\ge8$ at $c=1$.

See [Erdős problem 106](https://www.erdosproblems.com/106), the [parallel packing theorem](https://arxiv.org/abs/2411.07274), the [17-piece construction](https://github.com/Sprite143/erdos-106-counterexample) and [kylekaba's report, Section 4](https://github.com/kylekaba/erdos-problem-106/blob/main/ERDOS_106_REPORT.md). The latter uses boundary losses to bound minimum tilt. The present argument gives ranked cutoffs and a count near the walls. We make no priority claim.

## Verification

Run `python -B -O verify_walls.py` with Python 3.9 or newer. The script uses exact fractions for the four rows and selected constant inequalities. It also tests the general frame identity for every allowed rank at $4\le k\le100$. Only the displayed degree conversions use floating point. The geometry and the general theorems rely on the written proofs.
