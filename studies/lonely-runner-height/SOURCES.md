# Sources and dependencies

## Mathematical inputs

* [Jiaxuan Ren, Quantitative Bounds and Local Spectra for the Lonely Runner Problem, version 1.1](https://zenodo.org/records/25183000). Study H is the immediate reference for the height, folded residues, missing even speeds, inverse tests, implication tables, disjoint labels and integer pricing. The published TeX file used here carries the Zenodo MD5 a8d2f555be5d32454981a0055c842346. The all-population proof invokes Theorem H.1 at U ≤ 2N, the short-offset table in “Short prime offsets and small populations”, the cap computation in “Stronger bounds on the exceptional count” and the four-class interval computation in “Prime intervals from twenty million”. In particular the table starts at 320 for offsets 23 through 29. For the transfer to U ≤ 2N+6 see the [calculation for U ≤ 2N+4](https://github.com/Jiaxuanren030125/lonely-runner-quantitative-bounds/blob/1e0dd558a77ad718ff046ba786ff756b3c0e71a8/checks/height/rounds/R008/A/budget4.py). The supplied code does not replay Ren's entire proof.
* [Pierre Dusart, Estimates of Some Functions Over Primes without R.H.](https://arxiv.org/abs/1002.0442). Proposition 6.8 supplies one initial prime for the two sieve arguments.
* [Michael A. Bennett, Greg Martin, Kevin O'Bryant and Andrew Rechnitzer, Explicit bounds for primes in arithmetic progressions](https://doi.org/10.1215/ijm/1552442669). See [Theorem 1.2 and Table 1](https://arxiv.org/pdf/1802.00085#page=5) for the constants in the progressions modulo 8 and 16.

## Context and comparison

* [Fei Peng, Reflections and lonely runners](https://arxiv.org/abs/2612.20846v2) and [Bogdan Dumitru and Mihai Nacu, The lonely runner conjecture for speeds slightly above twice the number of runners](https://arxiv.org/abs/2612.35780). Their counts of moving runners are N − 1 here. Their asymptotic results and structural assumptions are distinguished in Section 1. The local tests use Peng §§ 5.2 and 5.3. For the modulus 2u + e see also Dumitru and Nacu § 8.
* [Peiwei Wu and Qian Peng, Lonely runners with speeds up to (2 + epsilon)n](https://zenodo.org/records/25114713), including losses at moduli with noninvertible residues. See also the [theorem statement](https://github.com/zxcipo753/lonely-runner-beyond-2n-unconditional/blob/2b877e6f0d29ac0374eab5d47f0da733b4681fc6/main.tex).
* [David H. Silver, companion archive](https://zenodo.org/records/25305946) and [the separate bounded-height Lean package](https://github.com/silverdavi/lonely-runner-beyond2k-palomar/tree/afe4871ed99c0b939acdb194a81fdd3939bf5136). The prime 2N + 1 and its absence give a stronger special case. That formalization does not verify the theorems here.
* [Weston Bettner and Anthony Rizzo, Lonely runners with speeds up to 3k+2 when 2k+1 is prime](https://zenodo.org/records/25588808), with k = N − 1. Their assumption concerns the missing prime 2N − 1.

## Files and checks

The verification code, implication traces, integer arrays and illustration are project material. The traces record finite mathematical deductions, with all premises reconstructed by the supplied checkers. No external proof code, paper files, datasets, solver binaries or font files are distributed. The public sources above are mathematical references. This work does not assert priority.

The PDF metadata identifies Typst 0.15.1. Embedded subsets and vector lettering serve document display. [Libertinus Serif](https://github.com/alerque/libertinus) and static [Pretendard](https://github.com/orioncactus/pretendard) use the SIL Open Font License. NewCMMath Book is covered by the [GUST Font License](https://mirrors.ctan.org/fonts/newcomputermodern/License.txt). See also [DejaVu Sans Mono license terms](https://github.com/dejavu-fonts/dejavu-fonts/blob/master/LICENSE). To rebuild with the fonts installed, run the following from the paper directory.

~~~text
typst compile Lonely-Runner-Height-EN-HJ-Yeo.typ
typst compile Lonely-Runner-Height-KO-HJ-Yeo.typ
~~~

See the code guide for the exact computation commands. Human expert review has not yet taken place.
