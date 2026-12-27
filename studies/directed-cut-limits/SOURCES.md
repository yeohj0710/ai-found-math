# Prior work and materials

# Recursive directed cuts for feedback arc sets

## Sources and scope

### Prior work

1. [Bringmann, Fischer, Haeupler and Latypov](https://doi.org/10.4230/LIPIcs.ICALP.2025.35), [Section 2 in the arXiv version](https://arxiv.org/pdf/2502.05687v1), use outgoing cost divided by smaller-side outgoing volume and the logarithm of its inverse share. They cut below a threshold to obtain lopsided expanders. Our rule compares to the minimum in each current component until acyclicity, or uses the weak diameter test in Section 16.
2. [Even, Naor, Schieber and Sudan](https://people.csail.mit.edu/madhu/papers/1995/fes-journ.pdf) give a feedback approximation by recursively rounding a metric solution. The examples here impose no lower bound on other algorithms.
3. [Leighton and Rao](https://www.cs.cornell.edu/~abrahao/tdg/papers/p787-leighton.pdf), Sections 2.3, 2.4 and 3.9, treat product demands, directed multicommodity flow and recursive directed balanced separation for feedback arcs. Their separator guarantee per level and the local minimization in this study are different assumptions.
4. [Li](https://arxiv.org/pdf/2505.10244v3), analysis of Algorithm 2, uses the random order of centers and estimates a harmonic sum. In Section 4 the centers are selected by future losses along one chain, and the cut uses a prefix of their common-radius balls.
5. [Chan and Sun](https://arxiv.org/pdf/1805.02042), Fact 1.1, use two vertices for a directed hyperedge, with a common arc between its input and output lists. Lemma 3 uses this graph representation with unit arc costs, independent lists of varying sizes, type-dependent lengths and removal of short cycles.
6. [Kannan, Vempala and Vetta](https://faculty.cc.gatech.edu/~vempala/papers/jacm-spectral.pdf), Section 3, Theorem 3.1 and Claim 1 in its proof, analyze recursive low-conductance cuts in undirected clustering. The smaller-side volume falls geometrically at successive visits. Their comparison concerns cluster conductance and the weight between clusters.
7. [Charikar and Chatziafratis](https://arxiv.org/pdf/1609.09548), Section 2, Claim 2.2 and Theorem 2.3, charge recursive sparsest cuts to size levels in an optimal hierarchy. Their cost weights an undirected cut by the size of the cluster being split. We make no novelty claim for the upper bounds at exponent zero.

### Search limits

The literature check covered directed sparsest and lopsided cuts, balanced separators, feedback approximation, recursive cut rules, terminal expansion and product-demand flow. The sources checked gave no lower bounds matching both ratios on one graph for every tie choice over the stated cost range. The constants and size threshold may depend on the fixed logarithmic exponent. We do not establish sharp dependence on the factor allowed in an approximate local cut. The search cannot certify priority.

### Code and figure

The checks generate their own finite examples and use only the Python standard library. The figure comes from the Typst drawing in this study. No third-party source libraries, papers, datasets, illustrations or separate fonts are included.

### Typesetting

The PDFs use embedded subsets and the SVG uses outlined symbols. The fonts and their notices are [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) and [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) under the SIL Open Font License 1.1, [New Computer Modern Math Book](https://mirrors.ctan.org/fonts/newcomputermodern/License.txt) under the GUST Font License, and [DejaVu Sans](https://github.com/dejavu-fonts/dejavu-fonts/blob/master/LICENSE) under the Bitstream Vera and applicable Arev terms with public-domain DejaVu changes.

# Directed girth and recursive sparse cuts

## Sources for directed girth and recursive sparse cuts

### Principal results and methods

1. [Bringmann, Fischer, Haeupler and Latypov](https://doi.org/10.4230/LIPIcs.ICALP.2025.35), [arXiv version](https://arxiv.org/pdf/2502.05687v1), Theorem 2.1 and Lemmas 2.5 and 2.6. We use their logarithmic cut denominator, dyadic growth of balls and the charge to the decrease in a volume potential. The logarithmic upper bound in this study builds directly on those arguments. The tightness observation on page 35:6 of the ICALP paper (page 5 of the arXiv text) concerns ordinary expanders. Lemma 7 in the proceedings (Lemma 2.6 on arXiv) gives an upper bound for lopsided expanders. We found no matching diameter lower bound for lopsided expanders in either version.
2. [Li](https://arxiv.org/pdf/2505.10244v3), Theorem 1, gives a directed low-diameter decomposition with the same order of loss. Exact recursive minimization is a more restrictive requirement.
3. [Li, Mowry and Rao](https://arxiv.org/pdf/2510.22721v1), Theorem 2.1, give a faster decomposition. The examples here do not analyze the running time or the loss of that algorithm.
4. [Filtser](https://arxiv.org/pdf/2509.23458v1), Section 8, problem 5, records the unrestricted logarithmic-loss question.
5. [Chafaï](https://arxiv.org/pdf/math/0211103v2), Section 3.1, treats tensorization for convex entropy functionals. Section 17 verifies the criterion and isolates the Lipschitz remainder for the required logarithmic powers.
6. [Beneš](https://doi.org/10.1002/j.1538-7305.1964.tb04103.x) studied rearrangeable switching networks. We use this classical principle. Section 19 gives the full argument for arbitrary even wire counts, adding intermediate matchings to keep the directed graph simple.
7. [Huang, Ma, Shapira, Sudakov and Yuster](https://arxiv.org/pdf/1202.2602v1) bound girth and the minimum feedback arc set in Eulerian digraphs using numbers of vertices and arcs. Our girth bounds use inequalities for all outgoing cuts.
8. [Kannan, Vempala and Vetta](https://faculty.cc.gatech.edu/~vempala/papers/jacm-spectral.pdf), Theorem 3.1, charge recursive partitions by smaller-side volume for undirected clustering.
9. [Charikar and Chatziafratis](https://arxiv.org/pdf/1609.09548), Section 2, charge recursive sparsest cuts by size levels in hierarchical clustering. We make no novelty claim for these accounting methods.

### Search limits

The search covered lopsided expansion, directed girth, feedback arc sets, Eulerian digraphs and recursive cut rules. It did not locate examples matching the joint bounds on shortest cycles, every outgoing cut and every exact recursive choice under the stated degree constraints. Priority is unverified. No lower bound on the loss of arbitrary decompositions follows from the examples.

### Code and figure

The checks generate their own finite examples and use only the Python standard library. The figure comes from the Typst drawing in this study. No third-party source libraries, papers, datasets, illustrations or separate fonts are included.

### Typesetting

The PDFs use embedded subsets and the SVG uses outlined symbols. The fonts and their notices are [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) and [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) under the SIL Open Font License 1.1, [New Computer Modern Math Book](https://mirrors.ctan.org/fonts/newcomputermodern/License.txt) under the GUST Font License, and [DejaVu Sans](https://github.com/dejavu-fonts/dejavu-fonts/blob/master/LICENSE) under the Bitstream Vera and applicable Arev terms with public-domain DejaVu changes.

# Limits of lopsided expansion for directed low-diameter decomposition

## Prior work and materials

### Mathematical sources

- Karl Bringmann, Nick Fischer, Bernhard Haeupler and Rustam Latypov, [Near-Optimal Directed Low-Diameter Decompositions](https://doi.org/10.4230/LIPIcs.ICALP.2025.35). The [full version](https://arxiv.org/abs/2502.05687v1) defines lopsided sparsity using outgoing volume. Its Theorem 2.1 gives the loss bound. Lemmas 2.5 and 2.6 give the decomposition and diameter arguments that motivate the questions here. A fixed change of logarithm base or strictness of the expansion threshold changes at most the constants used here.
- Jason Li, [Simpler and Faster Directed Low-Diameter Decompositions](https://arxiv.org/abs/2505.10244v3), Theorem 1. Jason Li, Connor Mowry and Satish Rao, [Faster Negative-Weight Shortest Paths and Directed Low-Diameter Decompositions](https://arxiv.org/abs/2510.22721v1), Theorem 2.1. These give faster algorithms at the same asymptotic loss.
- Arnold Filtser, [Stochastic Embedding of Digraphs into DAGs](https://arxiv.org/abs/2509.23458v1), Section 8, problem 5. The general loss question in that problem remains outside the scope of the lower bounds here.

The proof derives the entropy estimates used on the Poisson process. It uses standard facts including Stirling's bounds, the log-sum inequality and the Poisson limit for sums of Bernoulli variables. The two deletion rules are defined explicitly in the paper. No claim is made that they describe every implementation in the cited work.

### Data, code and figures

The examples are generated directly by the check program. There is no external dataset. The program uses only Python's standard library. The diagram comes from the study's Typst source. The package contains no third-party papers, code libraries or separate font files.

### Typesetting

The PDFs use embedded subsets and the SVG uses outlined symbols. The fonts and their notices are [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) and [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) under the SIL Open Font License 1.1, [New Computer Modern Math Book](https://mirrors.ctan.org/fonts/newcomputermodern/License.txt) under the GUST Font License, and [DejaVu Sans](https://github.com/dejavu-fonts/dejavu-fonts/blob/master/LICENSE) under the Bitstream Vera and applicable Arev terms with public-domain DejaVu changes.

# Further prior work

Added on 28 December 2026 after a second literature search.

- [Fox, Keevash and Sudakov, Directed graphs without short cycles](https://arxiv.org/abs/0809.4690), Theorem 1.2, bounds the shortest directed cycle in dense digraphs with large edge expansion. It is the dense counterpart of the girth upper bound here.
- Recent work on short directed cycles under minimum outdegree conditions (the Caccetta-Häggkvist problem) concerns a different hypothesis.

# 선행 연구

지름과 최단 순환의 상한은 Bringmann, Fischer, Haeupler, Latypov의 방법을 응용했습니다. 간선이 많은 그래프에서는 Fox, Keevash, Sudakov가 비슷한 상한을 증명했습니다. 로그를 붙이지 않은 비율의 상한은 이미 알려진 비용 배분 방법에서 나오므로 새 결과로 주장하지 않습니다. 동률을 어떻게 처리해도 성립하는 하한과 차수가 작은 예는 앞선 연구에서 찾지 못했습니다. 조사만으로 우선권을 판단할 수는 없습니다. 논문 제목과 정리 번호는 위의 영문 목록에 있습니다.
