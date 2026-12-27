#import "typeset.typ": accent
#let refn(i) = box[\[#i\]]
#let references = {
  set text(font:"Libertinus Serif",size:10.5pt)
  set par(leading:.55em,spacing:.75em,justify:false)
  let entry(n,who,title,id) = block(width:100%,above:7pt,below:7pt,
    grid(columns:(18pt,1fr),column-gutter:2pt,[#text(fill:accent)[#refn(n)]],
    [#who. #emph(title). #link("https://arxiv.org/abs/"+id)[arXiv:#id].]))
  entry(1,"K. Bringmann, N. Fischer, B. Haeupler and R. Latypov",
    "Near-Optimal Directed Low-Diameter Decompositions","2502.05687v1")
  entry(2,"J. Li, C. Mowry and S. Rao",
    "Faster Negative-Weight Shortest Paths and Directed Low-Diameter Decompositions","2510.22721v1")
  entry(3,"A. Salmasi, A. Sidiropoulos and V. Sridhar",
    "On constant multi-commodity flow-cut gaps for directed minor-free graphs","1711.01370v1")
  entry(4,"E. Galby, R. Sharma and B. van der Steenhoven",
    "A Polynomial Erdős-Pósa bound for Eulerian digraphs","2611.06250v1")
}
