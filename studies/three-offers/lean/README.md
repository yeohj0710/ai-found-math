# Lean proof of the four-fifths theorem

Lean 4.37.1, Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the two theorems and their axioms (propext, Classical.choice, Quot.sound).

- `ThreeOffers.four_fifths` (Offers.lean). `X 0, X 1, X 2` are independent, measurable, integrable and almost surely nonnegative real random variables on any probability space. There are an order `i, j, k` and two numbers `s, t` such that the rule "take the first offer if it is at least `s`, else the second if it is at least `t`, else the third" has expected payoff at least 4/5 of the expected maximum.
- `ThreeOffers.sharp` (Sharp.lean). For every `δ > 0` there are three such offers with positive expected maximum for which every order and every measurable stopping rule earn at most `4/5 + δ` times the expected maximum. The order is fixed before the first offer is seen.

Together they say that the infimum of V/M in the paper is 4/5. Randomised rules and orders that react to earlier offers are not covered.

To judge the statements, read the definitions `Offers` and `payoff` (Offers.lean) and `rule` (Sharp.lean).

The proof follows the paper with one shortcut: the third offer is not replaced by a law on finitely many points, only its continuation values are used. The integer polynomials of section 5 are multiplied and tested by the Lean kernel (`decide +kernel`), not by an external program.

The modules were first compiled one by one against an existing Mathlib build of the same version. Later `lake build` was run to the end on a copy of these files, with the Mathlib packages already on the machine. A fresh download of Mathlib was not tested.
