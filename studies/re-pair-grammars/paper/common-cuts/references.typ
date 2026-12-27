#import "style.typ": citekey, accent, muted

#let references(korean: false) = {
  let item(i, description, url, where) = block(width: 100%, above: 1.3em,
    below: 1.3em, breakable: false)[
    #set par(justify: false, leading: .61em)
    #grid(columns: (23pt, 1fr), column-gutter: 3pt,
      citekey(i), [#description #link(url, where)])
  ]
  set text(font: "New Computer Modern", lang: "en", size: 10.75pt)
  item(1, [N. J. Larsson and A. Moffat. _Offline dictionary-based compression_.
    Data Compression Conference, pp. 296-305, 1999.],
    "https://doi.org/10.1109/DCC.1999.755679", [doi:10.1109/DCC.1999.755679])
  item(2, [M. Charikar et al. _The smallest grammar problem_. IEEE Transactions
    on Information Theory 51(7), pp. 2554-2576, 2005.
    #link("https://doi.org/10.1109/TIT.2005.850116")[doi:10.1109/TIT.2005.850116]],
    "https://shelat.khoury.northeastern.edu/dl/GrammarIEEE.pdf", [Author copy, §VI])
  item(3, [H. Bannai, M. Hirayama, D. Hucke, S. Inenaga, A. Jeż, M. Lohrey
    and C. P. Reh. _The smallest grammar problem revisited_. IEEE Transactions
    on Information Theory 67(1), pp. 317-328, 2021.
    #link("https://doi.org/10.1109/TIT.2020.3038147")[doi:10.1109/TIT.2020.3038147]],
    "https://arxiv.org/abs/1908.06428", [arXiv:1908.06428, §3.3])
  item(4, [I. Furuya, T. Takagi, Y. Nakashima, S. Inenaga, H. Bannai and T. Kida.
    _MR-RePair: Grammar compression based on maximal repeats_.],
    "https://arxiv.org/abs/1811.04596", [arXiv:1811.04596, Lemmas 2 and 3])
  item(5, [R. Sennrich, B. Haddow and A. Birch. _Neural machine translation of
    rare words with subword units_. Association for Computational Linguistics,
    pp. 1715-1725, 2016.],
    "https://aclanthology.org/P16-1162/", [doi:10.18653/v1/P16-1162])
  item(6, [N. Nidhögg. _The left ripple of byte-pair encoding: certified lookbehind
    for every dictionary_. 2026.],
    "https://arxiv.org/abs/2611.13061", [arXiv:2611.13061, Lemma 8])
  item(7, [L. Kozma and J. Voderholzer. _Theoretical analysis of byte-pair encoding_.],
    "https://arxiv.org/abs/2411.08671", [arXiv:2411.08671])
  item(8, [K. Baliga, A. Xie and A. Byju. _Greedy BPE with replacement counts achieves
    the tight approximation ratio $(1-e^(-2))/2$_. 2026.],
    "https://arxiv.org/abs/2611.08671v3", [arXiv:2611.08671v3])
  item(9, [K. Baliga, A. Xie and A. Byju. _Pair-merge tokenisation is hard to
    approximate on binary strings and strongly NP-hard on unary datasets_. 2026.],
    "https://arxiv.org/abs/2611.13568", [arXiv:2611.13568])
  item(10, [D. Hucke. _A non-constant lower bound for grammar-based compression
    with Greedy_. 2026.],
    "https://arxiv.org/abs/2609.12106", [arXiv:2609.12106])
}
