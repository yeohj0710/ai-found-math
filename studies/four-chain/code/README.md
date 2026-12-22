# A sharp four-chain bound for nine parallel squares

H. J. Yeo, College of Pharmacy, Yonsei University. 21 December 2026. AI-assisted preprint, no external peer review.

[Illustrated paper](../paper/FourChain-EN-HJ-Yeo.pdf) | [LaTeX source](../paper/FourChain-EN-HJ-Yeo.tex) | [Exact checker](verify_four.py) | [Certificate](nine.json.gz)

Nine equal squares in a unit square give a total side length of three. Require four of the nine to fit side by side, allowing different heights. With all pieces parallel to the tray, the largest possible sum drops to **17/6**. The same result holds with the axes exchanged. The four projected intervals on the chosen axis may touch at their endpoints.

To see the lower bound, take a tray of side twelve. Place four squares of side three in the bottom row, three of side four in the middle, and two of side five at the top. The heights add to twelve. After scaling, the total is $34/12=17/6$.

## Consequence for ten pieces

Add a square of side $s$ that may rotate. If the ten sides sum to more than three, the [grid obstruction](../../ten-squares/README.md) requires a four-chain among the nine parallel pieces. The new bound therefore gives $s>1/6$. A separate argument bounding empty area around the tilted piece gives $s<573/1000$.

**The sum is strictly below 37/12 for every one-tilt packing.** Section 5 combines the new four-chain theorem with an inscribed square and an empty-area estimate. The maximum in this class lies between 3 (attained by a parallel layout) and 37/12 (excluded).

We do not settle the intermediate range of side lengths or arbitrary rotations. The sharpness claim applies only to the nine-piece theorem.

## Checking the result

Download this folder, keeping the compressed certificate beside the checker. Run `python verify_four.py` with Python 3.9 or newer. The checker uses the standard library. It verifies the example, the constants in the area estimate and the entire proof tree for the nine-piece upper bound.

| Orientations of the groups of 4, 3, 2 | Splits | Leaves |
| --- | ---: | ---: |
| HHH | 2,255 | 6,766 |
| HHV | 2,172 | 6,517 |
| HVH | 3,168 | 9,505 |
| HVV | 1,480 | 4,441 |
| Total | 9,075 | 27,229 |

The rank argument on page two reduces every eligible packing to one of these four starting cases. Each split allows all four directions in which a pair can separate. Each leaf adds inequalities with nonnegative integer weights to prove the bound for the whole branch. This covers continuous positions and sizes. A HiGHS search guided the splits and suggested weights. No solver or numerical tolerance is needed to verify them.

### Certificate format

The gzip file contains a JSON array of the four trees in table order. Each internal node is an array starting with zero, two piece labels and four child nodes in the order left, right, below, above. Each leaf starts with a positive denominator followed by alternating constraint indices and integer weights. Nonnegative indices start at zero in the row list built by the checker. Each split appends one row on the current path. A negative index refers to the upper bound of three for that numbered variable, with sides numbered 1 to 9, horizontal coordinates 10 to 18 and vertical coordinates 19 to 27.

## Prior work

[Baek, Koizumi and Ueoro](https://arxiv.org/abs/2411.07274) give the parallel optima used here for eight and thirteen squares. [Badger's seven-square](https://arxiv.org/abs/2610.22622) and [eight-square](https://arxiv.org/abs/2610.28504) papers use projection chains for prescribed sizes. [RO-BURa](https://github.com/RO-BURa/erdos106-f5-one-tilted-square/blob/main/PROOF.md) discusses corner triangles. [The staircase interface lemma in Section 4 of kylekaba's report](https://github.com/kylekaba/erdos-problem-106/blob/main/ERDOS_106_REPORT.md) concerns gaps next to a sloping line for nearly equal pieces. Our area estimate counts rectangles in the four triangles for arbitrary sizes.

Searches of the public literature, including arXiv and OpenAlex, did not locate an identical nine-square theorem. This does not establish priority. H. J. Yeo directed the project. OpenAI Codex developed the arguments, search, verification code, figures and text.
