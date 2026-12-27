#import "layout.typ": *
#let shift-rows() = {
  set text(font: sans, size: 10pt)
  set par(justify: false)
  let strip(r) = {
    let t = "a"*(8+r) + "b"*8 + "c"*12 + "d"*(8-r)
    let tint = (a: rgb("#d9e7f8"), b: rgb("#b4e1dd"), c: rgb("#c5d6f0"), d: rgb("#f3dfb7"))
    let cells = range(36).map(i => {
      let c = t.at(i)
      let v = if (0,8,16,20,28).contains(i) { 0.95pt+blue } else { 0.4pt+white }
      let u = if i >= 8+r and i < 28+r { 1.5pt+green } else { 0pt }
      grid.cell(fill: tint.at(c), stroke: (left:v, bottom:u), inset: (y:4pt))[#c]
    })
    grid(columns:(32pt,)+(1fr,)*36, align:center+horizon,
      [$r=#r$], ..cells)
  }
  block(width:100%, breakable:false, above:10pt, below:10pt)[
    #grid(columns:(32pt,8fr,8fr,4fr,8fr,8fr),align:center+horizon,
      [], [$A_a$], [$B_(a b)$], [$C$], [$A_c$], [$B_(c d)$])
    #v(3pt)
    #strip(1)
    #v(5pt)
    #strip(3)
  ]
}
