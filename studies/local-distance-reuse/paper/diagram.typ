#import "layout.typ": dark, soft, sea, amber, light, linecolor, fonts
#let flow(ko: false) = {
  set text(font: fonts(ko), size: if ko { 9.8pt } else { 10.6pt }, fill: dark)
  set par(justify: false)
  let put(x, y, w, content) = place(top+left, dx: x * 1pt, dy: y * 1pt,
    block(width: w * 1pt, align(center, content)))
  let arrow(x, y, xx, yy, c) = {
    let a = x * 1pt
    let b = y * 1pt
    let u = xx * 1pt
    let v = yy * 1pt
    place(top+left, line(start: (a,b), end: (u,v), stroke: 1.25pt + c))
    if y == yy {
      place(top+left, polygon(fill: c, (u,v), (u - 5pt,v - 2.6pt), (u - 5pt,v + 2.6pt)))
    } else {
      place(top+left, polygon(fill: c, (u,v), (u - 2.6pt,v - 5pt), (u + 2.6pt,v - 5pt)))
    }
  }
  let node(x, y, c, w: 7pt) = place(top+left, dx: x*1pt - w, dy: y*1pt - w,
    circle(radius: w, fill: white, stroke: 1.45pt + c))
  block(width: 448pt, height: 137pt, fill: rgb("#f5f9fa"), radius: 4pt)[
    #place(top+left, dx: 225pt, dy: 65pt, rect(width: 207pt, height: 58pt, fill: rgb("#e2f1ed"), radius: 4pt))
    #put(8,9,124,text(fill: amber, weight: 670, if ko { [먼저 열린 입구] } else { [Earlier entrance] }))
    #put(144,9,124,text(fill: sea, weight: 670, if ko { [새로 열린 입구] } else { [New entrance] }))
    #put(265,9,169,text(fill: dark, weight: 600, if ko { [입구가 바뀐 뒤의 계산] } else { [After the new offer] }))
    #put(265,29,169,if ko { [이전 경로의 도착값 $> 12$] } else { [Old arrival $> 12$] })
    #node(70,37,amber,w: 5pt)
    #node(206,37,sea,w: 5pt)
    #arrow(70,42,70,77,amber)
    #arrow(206,42,206,77,sea)
    #put(75,50,27,text(fill: amber, weight: 700)[18])
    #put(211,50,27,text(fill: sea, weight: 700)[12])
    #for i in range(5) {
      arrow(78+68*i,86,130+68*i,86,if i < 2 { amber } else { sea })
    }
    #for i in range(6) {
      let x = 70+68*i
      node(x,86,if i < 2 { amber } else { sea })
      put(x - 17,99,34,[$x_#(i+1)$])
    }
    #put(228,70,204,text(size: 8.4pt, fill: sea, weight: 600, if ko { [새 입구 뒤의 정점] } else { [Downstream vertices] }))
  ]
}
#let tags(ko: false) = {
  set text(font: fonts(ko), size: 10.4pt, fill: dark)
  set par(justify: false)
  block(width: 100%, fill: rgb("#f2f7f7"), radius: 3pt, inset: (x: 12pt,y: 11pt))[
    #grid(columns: (1fr, 1.2fr, 1fr, 1.2fr, 1fr, 1.2fr, 1fr), align: center+horizon,
      row-gutter: 6pt,
      [$i=0$], [], [$i=1$], [], [$i=2$], [], [$i=3$],
      text(fill: sea, weight: 675)[3], [$arrow.r$],
      text(fill: amber, weight: 675)[6], [$arrow.r$],
      text(fill: sea, weight: 675)[9], [$arrow.r$],
      text(fill: amber, weight: 675)[12])
  ]
}

#let quarters(ko: false) = {
  set text(font: fonts(ko), size: if ko { 9.4pt } else { 10.4pt })
  set par(justify: false)
  block(width: 100%, above: 9pt, below: 9pt)[
    #table(
      columns: (1fr,1fr,1fr,1fr), inset: (x: 3pt,y: 6pt), align: center+horizon,
      fill: (x,y) => if x==0 { rgb("#fbede3") } else if x==2 { light } else { rgb("#f4f7f8") },
      [$[0,S)$], [$[S,2S)$], [$[2S,3S)$], [$[3S,4S)$],
      text(weight: 660, fill: amber, if ko { [출발 위치 $i$] } else { [Origin $i$] }),
      [],
      text(weight: 660, fill: sea, if ko { [도착 간격 $j_i$] } else { [Gap $j_i$] }),
      []
    )
  ]
}
