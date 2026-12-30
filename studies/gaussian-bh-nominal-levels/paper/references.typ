#let ko = sys.inputs.at("lang", default: "en") == "ko"
#heading(if ko {"참고 문헌"} else {"References"})
#set text(size: 9.6pt, lang: "en")
#set par(justify: false, leading: .57em)
#let ref(n, label) = block(breakable:false, above:.85em, below:.85em)[#grid(columns:(1.95em,1fr),[\[#n\]],label)]
#ref(1)[Y. Benjamini and Y. Hochberg (1995). Controlling the false discovery rate: a practical and powerful approach to multiple testing. _J. R. Stat. Soc. B_ 57, 289–300. #link("https://doi.org/10.1111/j.2517-6161.1995.tb02031.x")[Journal article].]
#ref(2)[E. Dobriban (2026). The Benjamini-Hochberg procedure can fail to control the FDR for correlated two-sided Gaussian tests. _PNAS_ 123. #link("https://doi.org/10.1073/pnas.2626267123")[Journal article].]
#ref(3)[W. Meng (2026). Finite-dimensional counterexamples to FDR control of the Benjamini–Hochberg procedure under two-sided Gaussian dependence. #link("https://hexagonmath.org/pdf/2612.00070v1")[Hexagon 2612.00070v1], preprint.]
#ref(4)[L. Lei (2026). How much can Gaussian dependence inflate the Benjamini-Hochberg procedure's FDR? #link("https://arxiv.org/abs/2607.14812v4")[arXiv:2607.14812v4], preprint version.]
#ref(5)[W. J. Su (2018). The FDR-linking theorem. #link("https://arxiv.org/abs/1812.08965v1")[arXiv:1812.08965v1], preprint version.]
