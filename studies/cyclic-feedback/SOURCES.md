# Sources and credits

- [Keevash, Li, Mohar and Reed](https://people.maths.ox.ac.uk/keevash/papers/digraph-girth-chromatic-journal.pdf), Theorems 1 and 2. The comparison problem is maximum girth when more than two acyclic color classes are needed. For two colors their Theorem 1 uses the lexicographic square of a directed cycle. It places a directed cycle in each part and all arcs to the next part around an outer cycle. This gives the square-root lower scale. The minimum-set examples here satisfy a weaker hypothesis.
- [Irena Rusu](https://arxiv.org/pdf/1809.01998), Section 1. The three tasks are ordinary minimum feedback, existence of an acyclic feedback set and minimization subject to acyclicity.
- [Chekuri, Kamath, Kannan and Viswanath](https://chekuri.cs.illinois.edu/papers/CKKV15.pdf). The ordered source-sink constraints in Section 3 are the triangle-cast constraints. Their Theorem 4 gives a randomized rounding bound of 4 log(k+1).
- [Martino Lupini](https://zenodo.org/records/25157468), Theorem 1.1 and Section 2. Ordered cut lower bounds using interlacing and interval labels motivate overlapping windows in Section 4. Their lower bound for the full pattern uses a finite Ramsey argument and minimax over interval selections. Here coordinatewise arcs and nested windows give one fixed network and cost vector for every subset of the diagonal pairs.
- [Even, Naor, Schieber and Sudan](https://people.csail.mit.edu/madhu/papers/1995/fes-journ.pdf) study directed feedback and subset feedback by recursive graph cuts and metrics. [Bringmann, Fischer, Haeupler and Latypov](https://arxiv.org/pdf/2502.05687v1), Lemmas 2.5 and 2.6, use expansion with a logarithmic factor in the reciprocal mass. These methods underlie the measure accounting in Sections 9 and 10.

The [symmetric problem](https://arxiv.org/pdf/2208.09017) requires loss of mutual reachability. Ordered demands prescribe a direction. The [skew-symmetric problem](https://cse.iitkgp.ac.in/~skolay/papers/dskew.pdf) assumes a symmetry of the supply graph. The search across these terms, arXiv, Zenodo and the ordered multicut references did not identify the directed rounding bound of Section 3 or the all-subsets estimate of Lemma 4. This search cannot certify priority.

## Code and figure

The checks generate their own finite examples and use only the Python standard library. The figure comes from the Typst drawing in this study. No third-party source libraries, papers, datasets, illustrations or separate fonts are included.

## Typesetting

The PDFs use embedded subsets and the SVG uses outlined symbols. The fonts and their notices are [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) and [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) under the SIL Open Font License 1.1, [New Computer Modern Math Book](https://mirrors.ctan.org/fonts/newcomputermodern/License.txt) under the GUST Font License, and [DejaVu Sans](https://github.com/dejavu-fonts/dejavu-fonts/blob/master/LICENSE) under the Bitstream Vera and applicable Arev terms with public-domain DejaVu changes.

# 선행 연구

순환 없는 두 무리로 나눌 수 없는 유향 그래프에 대해 Keevash, Li, Mohar, Reed(2013)가 하한 차수 √n과 상한 √(3n log₂n log₂log₂n)을 증명했습니다. Mohar는 √n이 맞는 차수라고 추측했습니다. 이 연구는 상한을 O(√(n log log n))으로 낮추고, 최소 피드백 정점 집합에 관한 더 약한 조건에서는 차수를 확정했습니다. 조사한 문헌에서 같은 결과를 찾지 못했지만, 조사만으로 우선권을 판단할 수는 없습니다. 논문 제목과 정리 번호는 위의 영문 목록에 있습니다.
