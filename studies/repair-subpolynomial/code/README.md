# Finite checks

Run these commands from the directory containing this README with Python 3.10 or later, without optimization. Only the standard library is needed. There are no downloads, input files, compilation steps or network calls.

```text
python -B check.py
python -B check.py --extended
python -B check_positions.py
```

The extended check includes the smaller deterministic tests with a longer binary range and more seeded words. It is optional. Each command took less than one minute on one core with Python 3.13.14 in a clean copy. The proof does not use any computed value.

## Local checks in check.py

An occurrence of a pair is represented by its two labels and its position in the current row. Rows also retain the corresponding original cut positions. Disjoint counts are computed with a last-used-position counter per pair. Merging is carried out in a separate left scan.

For binary lengths 1 through 8 (through 10 with `--extended`), the first bit is fixed to zero by complement symmetry. Every choice is followed until the largest disjoint frequency is at most one. The three modes choose a pair maximizing the disjoint count, one maximizing the raw count, or any pair whose raw count is at least the disjoint maximum. Each of 80 additional seeded words (500 in the extended test) has one path per mode. The generator uses seed 314159. Counts include distinct decision paths, not just distinct inputs. No enumeration of optional one-match moves after the stopping point is needed.

- Check monotonicity, raw eligibility, the use of fresh labels, projected split types, skipped raw seams, lengths of constant stretches and overlap geometry. Some tests also use the wider range above half the initial maximum. The half shifts counted there occur before undoing terminal doublings.
- In the narrower range above three quarters, reconstruct the intermediate list by deferring fresh doublings, restore the omitted scans and compare token labels and cuts. For each distinct long covering token, try the applicable two-path comparisons inside it, both from the left and the right. When the common cut is farther in, check the subtree assertion in the intervening interval.
- For small factors test the local protection argument using the actual drop in maximum disjoint frequency as the threshold. The two sides of a candidate cut must be nonconstant up to surviving bracketing cuts at phase start. A local test is made when the minimum number of replacements over the range exceeds the drop up to the loss of that cut. A uniform intervening row is treated separately. This does not require the large sufficient value of K in the paper.
- The staggered rows and shifted triples exercise disagreement of the cuts. Some comparisons yield a rare pair only on one side. The long covering tokens supply the path examples, including the exact left example used in the paper and figure. A separate short input forces a deferred doubling.

### Extended check totals

| Quantity | Count |
| --- | ---: |
| Disjoint paths | 2,634 |
| Raw paths | 2,362 |
| Paths under the general choice rule | 3,171 |
| Scans on these paths | 22,934 |
| Intervals in the wider test, including constructed examples | 51,734 |
| Reconstructed intermediate lists | 43,581 |
| Path comparisons, left and right | 12 and 12 |
| Shifted path comparisons from the left | 12 |
| Protection comparisons, rare only on A, only on B, both | 30, 13, 27 |

## Position and substring checks

`check_positions.py` reads no external data. It imports the row representation from `check.py`.

1. Follow a greedy chain on 26 distinct symbols and the reversed example. Each uses 25 merges attaining both frequency maxima. The long merged token faces 24 surviving cuts with multiplicity one in the shortened copy. The two orientations give 48 such cuts.
2. Test the covering by separated first starts for binary words through length 10 up to complement and for short periodic and seeded words. Seed 314 gives repeated and nonrepeated contexts. The 4,232 tests produce 5,384 distinct extensions counted separately in each test.
3. Test the additive enlargement, grid alignment, coincidences and rank inequalities in Section 8. The 216 synthetic placements include sparse and tightly packed marks, both ends, interior tests and 72 instances requiring an enlarged radius. They exercise 5,656 centers, including 2,579 exact coincidences with a mark. These are abstract configurations with small q to test the geometry independently of the large sufficient threshold Q. No claim is made that all occur in actual parses.
4. For binary words through length 10 up to complement, compare direct left scans with the pair simulation for every eligible maximum-disjoint-frequency substring at the initial step. All 2,016 choices with maximum at least two gave the same token lists up to renaming.

These are finite tests of selected claims. They do not enumerate all word lengths, verify the asymptotic bound by experiment, compute minimum grammars or constitute a formal proof.
