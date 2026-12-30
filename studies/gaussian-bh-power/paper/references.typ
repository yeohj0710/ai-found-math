#let ko = sys.inputs.at("lang",default:"en")=="ko"
#heading(level:2,if ko {"참고 문헌"} else {"References"})
#set text(size:9.7pt,lang:"en")
#set par(justify:false,leading:.54em)
#let ref(n,label) = block(breakable:false, above:.72em, below:.72em)[#grid(columns:(1.95em,1fr),[\[#n\]],label)]
#ref(1)[Y. Benjamini and Y. Hochberg (1995). Controlling the false discovery rate: a practical and powerful approach to multiple testing. _J. R. Stat. Soc. B_ 57, 289–300. #link("https://doi.org/10.1111/j.2517-6161.1995.tb02031.x")[Journal article].]
#ref(2)[Y. Benjamini and D. Yekutieli (2001). The control of the false discovery rate in multiple testing under dependency. _Ann. Statist._ 29, 1165–1188. #link("https://doi.org/10.1214/aos/1013699998")[Journal article].]
#ref(3)[Z. Wei (2026). Uniform FDR consistency of the Benjamini-Hochberg procedure under Gaussian dependence. #link("https://arxiv.org/abs/2611.40273v2")[arXiv 2611.40273v2], preprint, Theorem 2.1.]
#ref(4)[E. Hoxha (2026). The worst-case false discovery rate of the Gaussian Benjamini-Hochberg procedure. #link("https://hexagonmath.org/pdf/2612.04743v1")[Hexagon 2612.04743v1], preprint, Theorem 1.]
#ref(5)[E. Hoxha (2026). A bound below one quarter for the Gaussian Benjamini-Hochberg coefficient. #link("https://hexagonmath.org/pdf/2612.04986v1")[Hexagon 2612.04986v1], preprint, Lemma 9, (2.10) and Section 12.]
