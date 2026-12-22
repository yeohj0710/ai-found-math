# Ten squares with one tilt

H. J. Yeo, College of Pharmacy, Yonsei University. 21 December 2026. AI-assisted preprint, no external peer review.

[Six-page illustrated proof](../paper/TenSquares-EN-HJ-Yeo.pdf) | [LaTeX](../paper/TenSquares-EN-HJ-Yeo.tex) | [Checker](verify.py) | [Integer coefficients](ten.json)

A square tray has side one. Put nine equal squares in three rows, then replace one with two half-sized squares. The sum of the ten side lengths is three. Could a single rotation beat this, even if we also change all sizes and positions?

**A partial obstruction.** Look at the nine pieces parallel to the tray. Project them all onto the floor of the tray, or all onto its left wall. A chain consists of pieces whose projected intervals have disjoint interiors on that one axis. They can be at different heights or offsets.

If neither axis admits a chain of four, the total is at most

$$
3-s\left(\frac{1+z^2/2}{\sqrt{1+z^2}}-1\right),
$$

where $s$ is the side of the tenth piece and $z$ is the tangent of its angle to the nearest axis. This is strictly below three at any positive tilt. The argument permits unequal pieces, gaps and boundary contacts.

For a one-tilt total greater than three, **all** of the following are necessary.

* The longest chain among the nine has length four.
* Any two such four-chains share a piece, even if the axes differ.
* The tilted side satisfies $1/6 < s < 573/1000$ by the [follow-up four-chain bound and area estimate](../../four-chain/README.md). These improve both endpoints in the original six-page note above.

We do not settle the remaining one-tilt cases or arbitrary rotations. The count of branches below concerns only the grid theorem.

## Reproduction

Run `python verify.py` in this directory with Python 3.9 or newer. No solver, network or third-party library is required. Expected output follows.

```text
cell 00: 3 identities, 768 combinations
cell 01: 6 identities, 2304 combinations
cell 02: 6 identities, 2304 combinations
cell 11: 222 identities, 20736 combinations
PASS: 26112 combinations, full closed slope interval [0,1].
```

The geometric reduction in Sections 1 to 3 and the area and projection arguments in Section 5 are human-readable proofs. Section 4 uses a finite certificate. The checker rebuilds the inequalities and tests 237 polynomial identities using exact arithmetic. It also enumerates all 26,112 choices of separating inequalities and confirms that each has a valid certificate. This enumerates discrete alternatives while covering all positions and slopes within the reduction.

## Reading the data

Each JSON key gives a representative pair of mark counts after a quarter turn if needed. Each entry in the list gives nonnegative integer weights in increasing powers of $h=z/(1-z)$. Missing weights are zero. The endpoint $z=1$ uses the highest coefficient slot of each weight.

* R is the strict row. W, S, E, N give the left wall, bottom wall, right and upper constraints of the parallel pieces. The two digits are the column and row starting at zero.
* wallx and wally keep the bounding box inside the corresponding near wall.
* A and B identify the diagonals in Section 3. Their last digit selects horizontal (0) or vertical (1) separation.
* T selects the horizontal (0), vertical (1) or sloping (2) inequality for the indicated neighbour.

An LP search suggested the weights. The polynomial proof is independent of numerical tolerances. On a copy, removing the first certificate in case 11 yields an uncovered combination. Increasing the first constant weight of R there by one breaks an identity.

## Context and credit

[Baek, Koizumi and Ueoro, Theorem 1.1](https://arxiv.org/abs/2411.07274) give the eight-piece bound used for the lower limit on $s$. [Silverstein with Claude Opus 5](https://github.com/Sprite143/erdos-106-counterexample) report a seventeen-square construction. [RO-BURa's five-square note](https://github.com/RO-BURa/erdos106-f5-one-tilted-square/blob/main/PROOF.md) also uses corner triangles. [Badger](https://arxiv.org/abs/2610.28504) studies prescribed lengths of eight parallel squares using, among other tools, disjoint projections. See also [Erdős problem 106](https://www.erdosproblems.com/106) and our [related constructions](../../side-sum/README.md).

We found no matching ten-piece grid bound in the problem discussion, public code and preprint searches, including arXiv, OpenAlex and GitHub. This is not a priority claim. H. J. Yeo directed the project. OpenAI Codex developed the arguments, certificate, verification code, figures and text.
