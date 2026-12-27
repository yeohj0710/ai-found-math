#import "layout.typ": ink, muted, accent, amber, shade, rule
#let sketch(ko: false) = {
  set text(font: if ko { ("Pretendard", "Libertinus Serif") } else { "Libertinus Serif" }, size: 10pt, fill: ink)
  let edge(x, y, X, Y, col, w: .9pt) = place(top + left,
    line(start: (x*1pt, y*1pt), end: (X*1pt, Y*1pt), stroke: w + col))
  let head(x, y, col) = place(top + left,
    polygon(fill: col, (x*1pt,y*1pt), ((x - 5)*1pt,(y - 2.5)*1pt), ((x - 5)*1pt,(y + 2.5)*1pt)))
  let dot(x, y, col, r: 3.3) = place(top + left, dx:(x - r)*1pt, dy:(y - r)*1pt,
    circle(radius: r*1pt, fill:col))
  let word(x, y, val, col:ink) = place(top + left, dx:x*1pt, dy:y*1pt, text(fill:col,val))
  block(width: 446pt, height: 148pt)[
    #place(top + left, dx:207pt,dy:4pt,rect(width:204pt,height:140pt,fill:shade,radius:4pt))
    #word(326,13,if ko { [뒤쪽 자식 $Y$] } else { [Later child $Y$] },col:accent)
    #edge(7,70,440,70,muted)
    #head(440,70,muted)
    #for i in range(13) {
      dot(20+34*i,70,if i==2 { amber } else if i >= 6 and i < 12 { accent } else { ink })
    }
    #edge(88,70,88,33,amber,w:1.2pt)
    #edge(88,33,309,33,amber,w:1.2pt)
    #head(305,33,amber)
    #dot(309,33,amber,r:4.0)
    #edge(309,39,309,64,amber,w:.5pt)
    #word(78,81,[$v_i$],col:amber)
    #word(300,15,[$w_i$],col:amber)
    #word(216,52,[$v_a$])
    #word(283,52,[$v_j$])
    #word(317,52,[$v_(j+1)$])
    #word(376,52,[$v_(a+b-1)$])
    #word(13,13,if ko { [중심 경로에서 잎으로 가는 간선] } else { [Edge from the spine to a leaf] },col:amber)
    #word(10,82,if ko { [거리순] } else { [Key order] },col:muted)
    #for (t,y) in ((6,107),(9,129)) {
      let x = 20+34*t
      for u in (x,x+34) { edge(u,75,u,y+6,rule,w:.62pt) }
      let start = if t == 6 { 5 } else { 12 }
      edge(start,y,x+27,y,accent)
      head(x+4,y,accent)
      for dx in (7,17,27) { dot(x+dx,y,accent,r:2.65) }
      dot(start,y,ink,r:2.65)
    }
    #word(80,94,if ko { [앞 경로에서 출발한 가지] } else { [Path from the prefix] })
    #word(80,116,if ko { [다른 정점에서 출발한 가지] } else { [Path from another prefix vertex] })
    #word(263,100,[$k = 3$],col:accent)
  ]
}


#let contact(ko: false) = {
  set text(font: if ko { ("Pretendard", "Libertinus Serif") } else { "Libertinus Serif" }, size: 10pt, fill: ink)
  let edge(x, y, X, Y, col, w: .9pt, faint: false) = place(top + left,
    line(start: (x*1pt, y*1pt), end: (X*1pt, Y*1pt),
      stroke: if faint { (paint: col, thickness: w, dash: "dashed") } else { w + col }))
  let dot(x, y, col, r: 3.4) = place(top + left, dx:(x - r)*1pt, dy:(y - r)*1pt,
    circle(radius: r*1pt, fill:col))
  let word(x, y, val, col:ink) = place(top + left, dx:x*1pt, dy:y*1pt, text(fill:col,val))
  let pair(x, col) = {
    edge(x,43,x,71,col)
    for y in (43,71) { dot(x,y,col) }
  }
  let link4(x, X, col, faint: false) = {
    for y in (43,71) {
      for Y in (43,71) { edge(x,y,X,Y,col,w: .75pt,faint:faint) }
    }
  }
  block(width: 446pt,height:137pt)[
    #place(top + left,dx:80pt,dy:1pt,rect(width:265pt,height:101pt,fill:shade,radius:5pt))
    #word(4,13,if ko { [앞 경로] } else { [Prefix] },col:muted)
    #word(122,13,if ko { [한 가지의 두 사본] } else { [Two copies of one path] },col:accent)
    #word(274,13,[$k=5$],col:accent)
    #word(370,13,if ko { [끝 경로] } else { [Tail] },col:amber)
    #link4(25,104,muted,faint:true)
    #for i in range(4) {
      link4(104+i*54,158+i*54,accent)
    }
    #link4(320,391,amber)
    #for x in (151,173) {
      for y in (43,71) { edge(158,y,x,121,muted,w:.70pt,faint:true) }
    }
    #edge(151,121,173,121,muted)
    #for x in (151,173) { dot(x,121,muted) }
    #word(183,116,if ko { [앞에서 제외된 보조 정점 쌍] } else { [Excluded guard pair] },col:muted)
    #pair(25,muted)
    #for i in range(5) {
      pair(104+i*54,accent)
    }
    #pair(391,amber)
    #word(91,81,if ko { [뿌리] } else { [Top] },col:accent)
    #word(279,81,if ko { [마지막 쌍] } else { [Last pair] },col:accent)
    #word(4,81,if ko { [제외] } else { [Excluded] },col:muted)
    #word(365,81,if ko { [다른 탐색] } else { [Other search] },col:amber)
  ]
}

#let overview() = {
  set text(font:"Libertinus Serif",fill:ink,size:11.5pt)
  set par(justify:false,leading:.6em)
  block(width:446pt)[
    #text(size:18pt,weight:750)[The cost of ordered shortest-path recursion]
    #v(7pt)
    Each returned tree component with a directed path on $k$ vertices must pass to ordered children, unless a base call gives its order.
    #v(6pt)
    #text(weight:700,fill:accent)[1. A narrow return reveals order.]
    A leaf separates from its parent. The later child restricts the leaf to at most $b+1$ gaps, where $b$ is the number of spine vertices it contains.
    #v(5pt)
    #sketch()
    #v(7pt)
    #line(length:100%,stroke:.6pt + rule)
    #v(7pt)
    #text(weight:700,fill:accent)[2. A wide return keeps paths intact.]
    In the digraph construction, remove keys below the first return key. Reaching the top of a surviving path from outside now requires visiting every position. Each line below stands for both arc directions.
    #v(4pt)
    #contact()
    #v(6pt)
    #block(width:100%,fill:shade,inset:(x:12pt,y:9pt))[
      #text(weight:700,fill:accent)[Comparison count $C$ and total return size $M$]
      #h(1fr)$(C+n)M = Omega(n^2 log n)$
    ]
  ]
}
