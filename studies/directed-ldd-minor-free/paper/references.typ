#import "typeset.typ": accent
#let refn(i) = box[\[#i\]]
#let papers(ko) = {
  set text(font:"Libertinus Serif",size:10.5pt)
  set par(leading:.53em,spacing:.67em,justify:false)
  let entry(n,who,title,id) = {
    block(width:100%,above:6pt,below:6pt,grid(columns:(18pt,1fr),column-gutter:2pt,
      [#text(fill:accent)[#refn(n)]],
      [#who. #emph(title). #if id.starts-with("https") {
          link(id)[Research report RR-1394-06 (2006)]
        } else {link("https://arxiv.org/abs/"+id)[arXiv:#id]}.]))
  }
  entry(1,"K. Bringmann, N. Fischer, B. Haeupler and R. Latypov",
    "Near-Optimal Directed Low-Diameter Decompositions","2502.05687v1")
  entry(2,"J. Li, C. Mowry and S. Rao",
    "Faster Negative-Weight Shortest Paths and Directed Low-Diameter Decompositions","2510.22721v1")
  entry(3,"S. An and A. Filtser",
    "Directed Low Diameter Decomposition for Structured Digraphs","2606.31560v1")
  entry(4,"K. Kawarabayashi and A. Sidiropoulos",
    [Embeddings of Planar Quasimetrics into Directed $ell_1$ and Polylogarithmic Approximation for Directed Sparsest-Cut],"2111.07974v1")
  entry(5,"C. Chekuri and R. Jain",
    "Node-Weighted Multicut in Planar Digraphs","2601.20038v1")
  entry(6,"V. Dujmović, P. Morin and D. R. Wood",
    "Layered Separators in Minor-Closed Graph Classes with Applications","1306.1595v9")
  entry(7,"I. Abraham and C. Gavoille","Object Location Using Path Separators",
    "https://dept-info.labri.fr/~gavoille/article/AG06a.pdf")
  entry(8,"M. Włodarczyk",
    "Polylogarithmic Shortest Path Decompositions for Minor-free Graphs in Near-linear Time","2612.36862v1")
}
