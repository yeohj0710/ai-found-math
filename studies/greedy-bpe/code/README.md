# Checks for the binary family

Use Python 3.10 or later with the standard library. Run from this directory without optimization.

```
python -B check.py
```

No compilation or input files are needed. The reference run used one core and took under a minute. The checks are independent of the proof.

- `family.py` gives the integer parameter choice and constructs the binary period. The proof uses very large inputs. Use `choose` for arithmetic only at those sizes. Calling `word` expands the entire period.
- `check.py` verifies all 24 orders of the final four bit-level pairs in the counting table, both branches of the 16-letter example, two direct counts of top-level transitions and 5,292 numerical choices of the budget.
- It also applies full scans directly to tiny instances of the same formulas below the conservative proof threshold. The counts in these finite trials are examples, not an exhaustive tie check for the full algorithm.

The two projection tests cover 69,632 and 1,048,576 symbols of the main word. Three direct runs with two unpadded periods each leave 1,410 tokens at step 285. In the padded example the input has 34,337 bits. With the same budget of 931 merges a full comparator reaches one token and a seeded greedy run switching score conventions leaves 124. Random tie choices use Python's standard pseudorandom generator. The precise last count can depend on the generator implementation.
