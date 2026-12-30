# Sources and credits

1. M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai and A. Shelat. [The Smallest Grammar Problem](https://doi.org/10.1109/TIT.2005.850116). IEEE Transactions on Information Theory 51(7), 2554–2576, 2005. Peer-reviewed journal article. [Author copy](https://shelat.khoury.northeastern.edu/dl/GrammarIEEE.pdf). Source of the global compression framework and earlier general upper bound.
2. Danny Hucke. [A Non-constant Lower Bound for Grammar-Based Compression with Greedy](https://arxiv.org/abs/2609.12106v1). Preprint, September 10, 2026. [Section 2 and the construction](https://arxiv.org/html/2609.12106v1). The precise global selection rule with left scanning, auxiliary forcing and the idea of counting factors after prescribed choices are relevant here. That paper gives an Ω(log n/log log n) lower bound along an infinite family over growing alphabets. The present argument uses alternating gap lengths, transmission of many bits through whole rows and weighted supports shared by many records.

The binary simulation uses the classical Thue-Morse sequence in Section 11. The needed spacing estimate and grammar are proved there from the two recurrences for parity of the binary digit sum. The ternary sequence in Section 13 is given by an explicit formula and is analyzed directly. No outside theorem is needed to derive either lower bound. No third-party paper, code, dataset or illustration is included. The check programs generate their own data.

Search on 30 December 2026 included arXiv and indexed Hexagon, Zenodo, GitHub and Lean pages, with extra queries restricted to the preceding six weeks. Terms included global Greedy, grammar-based compression, smallest grammar, lower bound, approximation ratio, polynomial, binary strings, alphabet reduction and fixed alphabets. The results examined did not supply a polynomial lower bound for this model. Search coverage is incomplete.

## Files and licenses

The diagrams are original. All inputs are generated locally by the included programs. No publication, external data file or standalone font is bundled. The paper sources use Typst 0.15.2 and share style.typ, figures.typ and references.typ. The two entry files include binary-en.typ and binary-ko.typ respectively. With static Pretendard available, run in the paper directory

```text
typst compile Greedy-Polynomial-EN-HJ-Yeo.typ
typst compile Greedy-Polynomial-KO-HJ-Yeo.typ
```

The PDFs embed font subsets. [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) and [Libertinus](https://github.com/alerque/libertinus/blob/master/OFL.txt) use the SIL Open Font License 1.1. [New Computer Modern](https://ctan.org/pkg/newcomputermodern) lists the GUST Font License and GPL with the font exception, depending on the face. The overview SVG uses a system font.

## 선행 연구

Charikar 등은 2005년에 전역 알고리즘의 상한 O((n/log n)^(2/3))을 보였습니다. Hucke는 2026년 공개 논문에서 문자 종류가 늘어나는 무한한 입력열에 대해 Greedy의 하한 Ω(log n/log log n)을 보였습니다. 여기서는 Hucke의 보조 문자열과 부분 문자열 수 계산에서 착안해 서로 다른 길이의 틈을 교대로 놓고 여러 행에서 같은 선택을 반복시킵니다. 이어서 문자 종류를 단계별로 줄여 0과 1만으로 원래 실행 전체를 보존합니다. arXiv와 검색에 잡히는 Hexagon, Zenodo, GitHub, Lean 자료를 최근 날짜 조건과 함께 검색했으나 이 문제의 다항식 하한을 찾지 못했습니다. 이 검색이 우선권을 보장하지는 않습니다.
