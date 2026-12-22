# Sources

## Prior work that must be credited

- H. Shibata and Y. Fujie, Sensitivity and Size Relationships of the Lempel-Ziv Factorization, arXiv:2608.03351v3 (2026). Theorem 19 is an upper bound of the same form for LZ-like encodings when the depth is at least log2(n/z). Theorem 24 is a matching lower bound when the depth is at least log2 n. The growth by a factor of order log n / log log n at polylogarithmic depth was therefore known for LZ77.
- H. Shibata and H. Bannai, String Representation Based on Substring Equation Systems, arXiv:2604.04377v5 (2026). Without a depth limit, bidirectional schemes are at most four times as large as the smallest system of equal substrings (Theorem 14). Section 6 already turns copy relations into a permutation with few pieces.
- H. Bannai, M. Funakoshi, D. Hendrian, M. Matsuda and S. J. Puglisi, Height-bounded Lempel-Ziv encodings, arXiv:2403.08209v2 (2024). The periodic rule with two remainder operations.
- F. Cicalese and F. Ugazio, arXiv:2403.15871v1 (2024), and Zs. Lipták, F. Masillo and G. Navarro, arXiv:2403.09893v2 (2024). Earlier work on LZ parsings with bounded access.
- P. Bille, I. L. Gørtz, R. Jessen, J. Li, S. R. Tarnow and R. Zhou, arXiv:2610.32818v2 (2026). Synchronized binary coding.

The paper lists all references.

## Files

- The paper source is `paper/paper.typ`. English: `typst compile --input lang=en paper.typ`. Korean: `typst compile --input lang=ko paper.typ`. The PDFs were made with Typst 0.15. The Korean version uses a fixed-weight copy of Noto Serif KR (SIL Open Font License) that is not in this folder.
- The code contains no third-party code or data.
