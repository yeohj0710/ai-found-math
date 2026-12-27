#let shift-diagram() = {
  let green = rgb("#0b675e")
  let ink = rgb("#17334d")
  let tint = rgb("#e1f3ee")
  let border = rgb("#85b8b3")
  let gray = rgb("#eef1f5")
  set text(font:"New Computer Modern Math",fill:ink,size:10.7pt)
  show math.equation: set text(font:"New Computer Modern Math",size:10.7pt)
  let tile(body, faded:false) = box(width: 49pt, height: 18pt, radius: 3pt,
    stroke: if faded { .5pt + rgb("#becbd5") } else { .5pt+border },
    fill: if faded { gray } else { tint })[
      #align(horizon+center,body)]
  let rail = text(fill:green)[$arrow.b$]
  align(center, grid(
    columns: (48pt,49pt,49pt,49pt,49pt,49pt,49pt), gutter: 6pt, row-gutter: 1pt,
    align: center+horizon,
    $x tilde mu$,[],tile($x(0)$),tile($x(1)$),tile($dots.h$),tile($x(T-1)$),tile($x(T)$,faded:true),
    [],[],rail,rail,[],rail,[],
    $y tilde nu$,tile($y(0)$,faded:true),tile($y(1)$),tile($y(2)$),tile($dots.h$),tile($y(T)$),[],
  ))
  v(6pt)
  align(center, text(fill:green)[$ (x,0) arrow.r (x,1) arrow.r dots.h arrow.r (x,R-1) arrow.r (y,0) $])
}
