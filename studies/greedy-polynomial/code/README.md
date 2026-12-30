# Checks for global Greedy

Run in the `code` directory with Python 3.10 or later, with assertions enabled. All four commands use only the standard library. Each took less than a minute in the test environment. No separate compilation, data files or downloads are needed.

```sh
python -B check.py
python -B check.py --extended
python -B binary.py
python -B binary.py --extended
```

The final line of each run should be `All checks passed.` The checks are optional. The proof is independent of the code.

## Growing alphabets in check.py

- Construct separator strings both by their index rule and by the small grammar. Check witness residues at dyadic widths for the spacing argument, and compare repeated strings literally at dyadic widths through 64.
- Compare the search for all highest-scoring factors with direct enumeration on random weighted lists. Letters are distinct within each list member. Use seeds 57361 and 993112 for the two runs.
- Simulate the main records, copies of each active auxiliary record with integer multiplicities, and all prescribed definitions, including edits to their right-hand sides. Within each component, no letter repeats. A candidate starting at a letter with a fixed, always available predecessor can be extended to the left without losing count. At each remaining starting letter the search groups common prefixes up to a split or end. Shorter prefixes with the same count cannot maximize. Check that each maximum in this search is unique and equals the prescription. Verify the separate upper bound on words containing active separators.
- Discard completed auxiliary components. The isolation proof explains why their private choices need no simulation. Neither command expands the huge raw input or runs Greedy to termination. The final size bound is a mathematical consequence of the count after erasure.
- For the parameters of the theorem at depths 5 and 6, check the two margins and the decision at each successive marker. Count projected factors by combining the recovered bit strings with the distinct cyclic windows at each starting cell. These two larger examples do not test maximization.

### Numerical checks

The four examples below use reduced parameters. The extended run uses different row sizes and random data.

| Run | Depth d | Cells k | Seed length e | Unique scheduled maxima | Projected factors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Default | 1 | 2 | 2 | 16 | 8 |
| Default | 2 | 4 | 4 | 96 | 64 |
| Extended | 1 | 6 | 3 | 48 | 64 |
| Extended | 2 | 5 | 4 | 120 | 128 |

The default run compares 300 random lists. With d = 5 it checks 32 margins and counts 753,664 projected factors. The extended run compares 1,500 lists. With d = 6 it checks 64 margins and counts 13,893,632 projected factors.

## Binary simulation in binary.py

- Check the two coordinate difference formulas at radices 128 and 131, including every pair of final digits for both types. At reduced radices 3 and 4, count preimages of the middle and junction pairs at heights 2 to 4 by expanding the letters.
- Check the distance between equal consecutive windows of dyadic signatures at lengths 1, 2, 3, 4, 5, 8 and 16. Check decoding of the two ternary halves. A short prefix does not test asymptotic uniformity.
- Generate five small alphabet expansions with a short aligned suffix. Test three states of each expansion, before any pair substitution, after half the prescribed pairs, and with two left. Every maximizing word in the observed states must be one of the remaining pairs. This samples possible orders without requiring the sampled partial histories to be optimal.
- On literal binary inputs, search all editable right-hand sides by extending common prefixes. An ineligible prefix has no eligible extension. Compute disjoint counts by ascending start position in each rule. At each visited state check all tied winners for the prescribed form or a permitted intervening choice. Follow one path, using the last tied word and a reverse disjoint scan on seeds 123 and 139, and the first tied word and a forward scan otherwise. Verify the separated suffix, uniqueness of the cuts, and the absence of its internal pairs elsewhere.
- These finite examples use short runs and balanced shuffled connectors in place of the long ternary sequence. Stop when the target letters have been formed. This is a test of the mechanism on reduced examples, separate from the proof for all large lengths.

| Run | Seed | Input bits | Prescribed steps | Intervening steps |
| --- | ---: | ---: | ---: | ---: |
| Default | 44 | 8,096 | 4 | 0 |
| Default | 8 | 29,954 | 4 | 4 |
| Extended | 123 | 51,885 | 4 | 4 |
| Extended | 404 | 17,399 | 4 | 2 |
| Extended | 139 | 16,943 | 4 | 2 |

The extended run also checks a negative control. With seed 92, central lengths (25, 15, 13, 6) and populations (800, 142, 44, 12), the length is 27,886. After the initial step a candidate consisting of 13 zeros followed by 10 wins with score 2,674. This is an expected failure of the desired schedule when using parameters far below the hypotheses of Section 15.
