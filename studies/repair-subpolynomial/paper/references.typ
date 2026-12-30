#let previous = "https://github.com/yeohj0710/ai-found-math/tree/main/studies/re-pair-grammars"
#let titles = (
  [N. J. Larsson and A. Moffat. #link("https://doi.org/10.1109/DCC.1999.755679")[Offline Dictionary-Based Compression]. Data Compression Conference, 1999, §2.2.],
  [M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai and A. Shelat. #link("https://doi.org/10.1109/TIT.2005.850116")[The Smallest Grammar Problem]. IEEE Transactions on Information Theory 51(7), 2554–2576, 2005, §§VI.D and VI.G.],
  [H. Bannai, M. Hirayama, D. Hucke, S. Inenaga, A. Jeż, M. Lohrey and C. P. Reh. #link("https://doi.org/10.1109/TIT.2020.3038147")[The Smallest Grammar Problem Revisited]. IEEE Transactions on Information Theory. 67(1), 317–328, 2021. #link("https://arxiv.org/abs/1908.06428v1")[arXiv:1908.06428v1], Theorem 3.7 and the following discussion.],
  [N. Nidhögg. #link("https://arxiv.org/abs/2611.13061v1")[The Left Ripple of Byte-Pair Encoding: Certified Lookbehind for Every Dictionary]. arXiv:2611.13061v1, 2026, Lemma 8.],
  [H. J. Yeo. #link(previous)[How far Re-Pair can be from the smallest grammar]. AI-found Math, 2026. Paper 1, _Common cuts and the approximation ratio of Re-Pair_. Paper 2, _A superlogarithmic lower bound for Re-Pair on binary strings_, Theorem 1. Paper 4, _Re-Pair and the cube root of the length_, §§1, 7 and 8.],
  [K. Baliga, A. Xie and A. Byju. #link("https://arxiv.org/abs/2611.08671v3")[Greedy BPE with Replacement Counts Achieves the Tight Approximation Ratio $(1-e^(-2))/2$]. arXiv:2611.08671v3, 2026.],
  [T. Kociumaka, G. Navarro and N. Prezza. #link("https://arxiv.org/abs/1910.02151")[Toward a Definitive Compressibility Measure for Repetitive Sequences]. IEEE Transactions on Information Theory 69(4), 2074–2092, 2023, §II.],
)
#let bib(lang) = {
  let statuses = if lang == "ko" {
    ("심사 논문.", "심사 논문.", "심사 논문.", "프리프린트.",
     "공개 연구 자료. 사람 전문가의 심사는 아직 없다.", "프리프린트.", "심사 논문.")
  } else {
    ("Peer-reviewed conference paper.", "Peer-reviewed journal article.",
     "Peer-reviewed journal article.", "Preprint.",
     "Public study. No human expert review recorded.", "Preprint.", "Peer-reviewed journal article.")
  }
  titles.enumerate().map(((i, t)) => [#t #statuses.at(i)])
}
