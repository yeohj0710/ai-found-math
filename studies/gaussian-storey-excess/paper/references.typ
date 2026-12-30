#let ko = sys.inputs.at("lang", default: "en") == "ko"
#heading(if ko {"참고 문헌"} else {"References"})
#set text(size: 9.8pt, lang: "en")
#set par(justify: false, leading: .58em)
#let ref(n, label) = block(breakable:false, above:.9em, below:.9em)[#grid(columns:(1.95em,1fr),[\[#n\]],label)]
#ref(1)[Y. Benjamini and Y. Hochberg (1995). Controlling the false discovery rate: a practical and powerful approach to multiple testing. _J. R. Stat. Soc. B_ 57, 289–300. #link("https://doi.org/10.1111/j.2517-6161.1995.tb02031.x")[Journal article].]
#ref(2)[J. D. Storey, J. E. Taylor and D. Siegmund (2004). Strong control, conservative point estimation and simultaneous conservative consistency of false discovery rates: a unified approach. _J. R. Stat. Soc. B_ 66, 187–205. #link("https://doi.org/10.1111/j.1467-9868.2004.00439.x")[Journal article].]
#ref(3)[G. Blanchard and É. Roquain (2009). Adaptive false discovery rate control under independence and dependence. _Journal of Machine Learning Research_ 10, 2837–2871, Proposition 17. #link("https://www.jmlr.org/papers/v10/blanchard09a.html")[Journal article].]
#ref(4)[Z. Wei (2026). Uniform FDR consistency of the Benjamini–Hochberg procedure under Gaussian dependence. #link("https://arxiv.org/abs/2611.40273v2")[arXiv:2611.40273v2], preprint, Section 3.]
#ref(5)[E. Hoxha (2026). The worst-case false discovery rate of the Gaussian Benjamini–Hochberg procedure. #link("https://hexagonmath.org/2612.04743v1")[Hexagon 2612.04743v1], preprint, Sections 2–5.]
#ref(6)[P. Heesen and A. Janssen (2014). #link("https://arxiv.org/abs/1410.8290")[arXiv:1410.8290], preprint, Section 6.2.]
