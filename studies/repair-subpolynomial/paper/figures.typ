#import "style.typ": accent, ink, muted, pale, rule, sans

#let cell(span, value, fill: rgb("#eef2f4"), color: ink) = grid.cell(
  colspan: span, inset: 1.1pt,
  block(width: 100%, height: 18pt, fill: fill, radius: 1.8pt)[
    #align(center + horizon, text(font: sans, weight: 550, size: 9pt, fill: color, value))
  ])
#let blank(n) = grid.cell(colspan: n)[]
#let row(s) = align(center+horizon, text(font: sans, size: 9.5pt, weight: 650, s))
#let triple() = block(width: 100%, breakable: false)[
  #grid(columns: (22pt,) + (1fr,) * 11, row-gutter: 1pt,
    [], ..("0","1","2","3","4","5","6","6","6","7","8").map(i => row(i)),
    row("P"), cell(11, [01234566678], fill: ink, color: white),
    row("B"), blank(1), cell(6,[123456]), cell(2,[66], fill: accent, color: white),
    cell(1,[7]), cell(1,[8]),
    row("A"), blank(2), cell(1,[2]), cell(1,[3]), cell(1,[4]), cell(1,[5]),
    cell(2,[66], fill: accent, color: white), cell(1,[6]), cell(1,[7]), cell(1,[8]))
]
#let spanview(ko) = block(width: 100%, breakable: false)[
  #set text(font: sans, fill: muted, size: 9pt)
  #let tag(a) = grid.cell(colspan: 2, align: center, inset: (bottom: 2pt), a)
  #grid(columns: (1fr,) * 14, row-gutter: 1pt,
    tag($y_(i-t-4q)$), tag($y_(i-t)$), tag($y_i$), tag($y_(i+q)$),
    tag(text(fill: accent, [$x$])), tag($y_(i+t)$), tag($y_(i+t+4q)$),
    blank(1), cell(2,[$4q$]), cell(2,[$t$]),
    cell(2,[$q$], fill: accent, color:white), cell(2,[$q$]),
    cell(2,[$t-2q$]), cell(2,[$4q$]), blank(1),
    blank(3), cell(8, if ko { [안쪽 구간의 길이 $D_t$] } else { [Inner span $D_t$] },
       fill:pale, color:accent), blank(3),
    blank(1), cell(12, if ko { [바깥 구간의 길이 $D_(t+4q)$] } else { [Outer span $D_(t+4q)$] },
       fill: ink, color:white), blank(1))
]
