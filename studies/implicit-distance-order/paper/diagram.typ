#import "layout.typ": dark, soft, sea, amber, light, linecolor, fonts
#let order-picture(ko: false) = {
  set text(font: fonts(ko), size: if ko { 9.8pt } else { 10pt }, fill: dark)
  set par(justify: false)
  let put(x, y, w, content) = place(top+left, dx: x*1pt, dy: y*1pt, block(width: w*1pt, align(center, content)))
  let bar(a,b,y,c) = place(top+left, dx: (124+19*a)*1pt, dy: y*1pt,
    rect(width: ((b - a)*19 - 2)*1pt, height: 23pt, fill: c, radius: 2pt))
  let token(a,y,c,t) = {
    place(top+left, dx: (125+19*a)*1pt, dy: (y+3)*1pt, circle(radius: 8.5pt, fill: c))
    put(124+19*a,y+6,19,text(size: 10pt,fill: white,weight: 650,t))
  }
  let idle = rgb("#e3eaed")
  let right = rgb("#f9e2ca")
  let keep = rgb("#d2ebe7")
  block(width: 448pt, height: 152pt, fill: rgb("#f5f9fa"), radius: 4pt)[
    #for i in (0,4,8,12,16) {
      put(111 + i*19,10,25,text(size: 9.4pt, fill: soft, weight: 550)[#i])
      place(top+left, dx: (123+i*19)*1pt, dy: 22pt, line(end:(0pt,99pt),stroke:(paint:linecolor,thickness:0.65pt,dash:"dashed")))
    }
    #put(5,33,111,text(weight: 650, if ko { [분할 전] } else { [Before the cuts] }))
    #put(5,67,111,text(weight: 650, if ko { [4에서 분할] } else { [Cut at 4] }))
    #put(5,101,111,text(weight: 650, if ko { [8에서 분할] } else { [Cut at 8] }))
    #bar(0,16,26,keep)
    #bar(0,4,60,idle)
    #bar(4,16,60,keep)
    #bar(4,8,94,keep)
    #bar(8,16,94,right)
    #for y in (26,60,94) {
      token(5,y,sea,[w])
      token(12,y,amber,[v])
    }
    #put(112,128,142,text(fill:sea,weight:660,if ko { [기준점이 남는 구간] } else { [Range retaining w] }))
    #put(266,128,167,text(fill:amber,weight:660,if ko { [곁가지 정점이 멈추는 구간] } else { [Range where v stops] }))
  ]
}
#let brackets(ko:false) = {
  set text(font: fonts(ko), size: 10.2pt, fill:dark)
  set par(justify: false)
  table(columns: (1fr,)*7,
    align: center+horizon,stroke:1pt+white,
    fill: (x,y) => if x in (1,5) { rgb("#f9e2ca") } else if x==3 { rgb("#d2ebe7") } else { rgb("#edf3f5") },
    inset: (x:1pt, y:6pt),
    [1],[2],[3],[4],[5],[6],[7],
    if ko {[여분]} else {[Spare]}, text(fill:amber,weight:650, if ko {[왼쪽 경계]} else {[Left cut]}),
    if ko {[간격]} else {[Gap]}, text(fill:sea,weight:650,if ko {[남김]} else {[Keep]}),
    if ko {[간격]} else {[Gap]}, text(fill:amber,weight:650, if ko {[오른쪽 경계]} else {[Right cut]}),
    if ko {[여분]} else {[Spare]})
}
