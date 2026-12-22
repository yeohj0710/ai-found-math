# Sources

## Prior work that must be credited

- M. Charikar et al., The smallest grammar problem, IEEE Transactions on Information Theory 51, 2554-2576 (2005). They reduced producing many unary lengths to the smallest grammar problem. This is the known direction of Theorem 2.
- T. Kociumaka, G. Navarro and N. Prezza, arXiv:1910.02151v3 (2021). Run-length grammars of size O(δ L(δ)). This can be smaller than the bound of Theorem 1 when δ is small.
- T. Kociumaka, G. Navarro and F. Olivares, arXiv:2206.00781v4 (2023). The restricted local parsing used as the starting point.
- G. Navarro and A. Pacheco, arXiv:2406.00221v4 (2025). General run-length grammars.
- W. Rytter (2003), A. Jeż, arXiv:1301.5842v3, and D. Hucke, arXiv:2609.12106v1 (2026). Logarithmic approximations, and a lower bound for the Greedy algorithm.
- N. Alon and B. Schieber (1987), arXiv:2406.06321. Range products.
- H. J. Yeo, A sublogarithmic approximation for the smallest grammar, https://hyeongjunyeo.vercel.app/en/math/smallest-grammar. A separate public study, also found by an AI model. It lowers the ratio for ordinary grammars directly. The present study treats grammars with repeat rules, and shows that lowering the ordinary ratio further comes down to one-letter texts.

The paper lists all references.

## Files

- The paper source is `paper/paper.typ`. English: `typst compile --input lang=en paper.typ`. Korean: `typst compile --input lang=ko paper.typ`. The PDFs were made with Typst 0.15. The Korean version uses a fixed-weight copy of Noto Serif KR (SIL Open Font License) that is not in this folder.
- The code contains no third-party code or data.
