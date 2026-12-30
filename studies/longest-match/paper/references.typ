#let papers = (
  [M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai and A. Shelat. #link("https://doi.org/10.1109/TIT.2005.850116")[The Smallest Grammar Problem]. _IEEE Transactions on Information Theory_ 51(7), 2554–2576, 2005, §§VI.D and VI.E. #link("https://shelat.khoury.northeastern.edu/dl/GrammarIEEE.pdf")[Author copy].],
  [H. Bannai, M. Hirayama, D. Hucke, S. Inenaga, A. Jeż, M. Lohrey and C. P. Reh. #link("https://doi.org/10.1109/TIT.2020.3038147")[The Smallest Grammar Problem Revisited]. _IEEE Transactions on Information Theory_, 2021. #link("https://arxiv.org/abs/1908.06428")[Author version], concluding discussion.],
  [D. Hucke and C. P. Reh. #link("https://doi.org/10.3390/a14020065")[Approximation Ratios of RePair, LongestMatch and Greedy on Unary Strings]. _Algorithms_ 14(2), 65, 2021, §5.],
)
#let bib(lang) = papers.map(p => [#p #if lang == "ko" [심사 논문.] else [Peer-reviewed journal article.]])
