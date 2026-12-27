# Mathematical sources and licenses

## Ordered cuts

- [Chekuri, Kamath, Kannan and Viswanath, Delay-Constrained Unicast and the Triangle-Cast Problem](https://chekuri.cs.illinois.edu/papers/CKKV15.pdf). Theorems 1-4 and Sections III-VI give the communications model, the generalized network sharing bound, repeated blocks, the logarithmic comparison with routing and the ordered demand question. The study uses their definitions of coding capacity and routing, including the order of the source times.
- [Chekuri and Madan, Approximating Multicut and the Demand Graph](https://chekuri.cs.illinois.edu/papers/multicut-demand-graph.pdf). Question 1, Corollary 1.1 and Theorem 1.2 distinguish the distance relaxation from the constant approximation for undirected skew multicut and provide the fixed-pattern hardness implication used conditionally in Section 9. Section 9 assumes P differs from NP and uses the edge-value Unique Games statement. [OpenAI, The Unique Games Theorem](https://github.com/openai/math/blob/main/preprints/The-Unique-Games-Theorem-September-23-2026/paper.pdf), Theorem 1.1, gives the corresponding reduction from 3SAT. These external hardness results have not been independently verified here.
- [Erbacher, Jaeger, Talele and Teutsch](https://arxiv.org/abs/1407.7498) discuss multicut with a linear terminal order. [Bérczi, Chandrasekaran, Király and Madan](https://karthik.ise.illinois.edu/pubs/linear-3-cut.pdf), pages 414-415, describe reductions between the directed patterns and the logarithmic gap bound. Reversing both lists changes the convention on inequalities.
- [Martino Lupini, Unbounded integrality gaps for skew multicut and directed linear cut](https://zenodo.org/records/25157468), Theorem 1.1 and Section 2. The public record is dated December 14, 2026 and licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It proves a lower bound of order log-star for all three problems. The current study uses the interval-selection viewpoint, the attachment of terminals ordered by interval endpoints, and the unit-cost path replacement. The lower bounds here use a monotone test with nested intervals and a separate test with prefixes. Lupini discusses [Kalton's interlacing graphs](https://doi.org/10.1093/qmath/ham018). No source file from that record is distributed here.

## Other inputs

- [Cohen, Lyu, Nelson, Sarlós and Stemmer](https://arxiv.org/abs/2211.06387v1), Sections 4.1-4.3. The cumulative adjacency notion and recursive domain reduction are relevant to Sections 7-8. The two-multiset construction adapts their Algorithm 6, including its prefix decoder and independence argument, to a disagreement probability for a common selector. It changes the domain parameters and couples two encodings. That work credits the earlier construction of [Bun, Nissim, Stemmer and Vadhan](https://arxiv.org/abs/1504.07553). The new bounds concern cuts and interval selection.
- [Keevash, Li, Mohar and Reed](https://people.maths.ox.ac.uk/keevash/papers/digraph-girth-chromatic-journal.pdf), Theorems 1 and 2. These are the comparison bounds for girth under a restriction on acyclic vertex colorings. Their lower bound and the square-root question are important for interpreting Section 11. A later study in this repository, [directed-network-decomposition](../directed-network-decomposition/README.md), removes the remaining factor √(log log n) from the girth bound.

## Code and figure

The checks generate their own finite examples and use only the Python standard library. The figure comes from the Typst drawing in this study. No third-party source libraries, papers, datasets, illustrations or separate fonts are included.

## Typesetting

The PDFs use embedded subsets and the SVG uses outlined symbols. The fonts and their notices are [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) and [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) under the SIL Open Font License 1.1, [New Computer Modern Math Book](https://mirrors.ctan.org/fonts/newcomputermodern/License.txt) under the GUST Font License, and [DejaVu Sans](https://github.com/dejavu-fonts/dejavu-fonts/blob/master/LICENSE) under the Bitstream Vera and applicable Arev terms with public-domain DejaVu changes.

# Further prior work

Added on 28 December 2026 after a second literature search.

- The upper bounds of order log k known before are in the papers of Chekuri, Kamath, Kannan and Viswanath, of Chekuri and Madan, and of Bérczi, Chandrasekaran, Király and Madan listed here.

# 선행 연구

세 격차가 끝없이 커진다는 사실은 Lupini가 2026년 12월에 log* k 차수의 하한으로 먼저 증명했습니다. 로그 상한은 Chekuri, Kamath, Kannan, Viswanath와 Chekuri, Madan, 그리고 Bérczi, Chandrasekaran, Király, Madan이 보였습니다. 이 연구는 세 격차가 커지는 정확한 차수를 정했습니다. 조사한 문헌에서 같은 상한과 하한을 찾지 못했지만, 조사만으로 우선권을 판단할 수는 없습니다. 논문 제목과 정리 번호는 위의 영문 목록에 있습니다.
