# Sources

- P. Keevash, Z. Li, B. Mohar, B. Reed, *Digraph girth via chromatic number*, SIAM J. Discrete Math. 27 (2013), 693-696. The question, the lower bound (proved again in Section 8 and in Lean), the upper bound with logarithms, and the conjecture for two colours.
- Two earlier studies in this repository, [ordered-cuts](../ordered-cuts/README.md) and [cyclic-feedback](../cyclic-feedback/README.md) (December 2026): O(√(N log log N)) for two colours. The second says that O(√N) is open. The first names the remaining factor.
- A. Harutyunyan, B. Mohar, *Two results on the digraph chromatic number*, Discrete Math. 312 (2012). A directed cycle of length o(N) if two colours do not suffice.
- N. Linial, M. Saks, *Low diameter graph decompositions*, Combinatorica 13 (1993), 441-454. The undirected decomposition with a logarithm. Read through the account in M. Elkin, O. Neiman, [arXiv 1602.05437](https://arxiv.org/abs/1602.05437).
- P. Papasoglu, *Uryson width and volume*, [arXiv 1909.03738](https://arxiv.org/abs/1909.03738), and *Polynomial growth and asymptotic dimension*, [arXiv 2107.01972](https://arxiv.org/abs/2107.01972). The method of minimal separating sets behind the short undirected proof in Section 1.
- K. Bringmann, N. Fischer, B. Haeupler, R. Latypov, [arXiv 2502.05687](https://arxiv.org/abs/2502.05687). Directed low-diameter decompositions by random arc sets.
- S. Premkrishna, *Directed girth and acyclic sets*, GitHub, 22 December 2026. A nearby question, also with a Lean proof.
- Lean 4.37.1 and Mathlib v4.37.1 (Apache 2.0), used as libraries and not included.
- KaTeX (MIT) and Chromium were used to print the PDFs. They are not included.

# 선행 연구

Keevash, Li, Mohar, Reed가 2013년에 순환 길이의 하한을 증명했고, 상한은 로그가 붙은 꼴로 증명했습니다. 그 논문은 색이 두 개면 로그를 뺄 수 있다는 Mohar의 추측을 소개합니다. 모든 길이 양방향인 그래프의 경우는 Linial과 Saks(1993)의 결과와 Papasoglu의 방법으로 이미 알 수 있습니다. AI가 문헌을 찾아봤지만 일방통행 그래프에서 로그가 없는 결과는 보지 못했습니다. 찾아보지 못한 문헌도 있어서, 전에 없던 결과라고 말할 수는 없습니다. 논문 제목은 위의 영문 목록에 있습니다.
