#import "style.typ": ink, muted, accent, pale, rule, sans

#let gap(lang) = {
  let ko = lang == "ko"
  let warm = rgb("#b25c28")
  let light = rgb("#e2ebed")
  let pane(n,c) = align(center+horizon, box(
    width: 100%, height: 24pt, fill: c, radius: 2pt,
    align(center+horizon,text(font: sans, weight: 600, size: 10pt,
      fill: if c == light { ink } else { white }, n))))
  let cap(s) = align(center+horizon,text(font: sans, size: 9pt, fill: muted, weight: 550,s))
  let showrow(zero) = {
    let digit = if zero {"0"} else {"1"}
    let consumed = if zero {1} else {5}
    grid(columns: (38pt,1fr), column-gutter: 9pt, align: horizon,
      align(center,text(font: sans, size: 11pt, weight: 700, fill: ink,digit)),
      grid(columns: if zero {(1fr,2fr,5fr)} else {(5fr,2fr,1fr)},
        column-gutter: 2pt, pane(str(consumed),accent), pane("2",light), pane(str(6-consumed),warm)))
  }
  block(width:100%, inset:(x:10pt, y:10pt), breakable:false,
    stroke:0.5pt+rule, radius:4pt)[
    #set par(justify:false)
    #grid(columns:(38pt,1fr),column-gutter:9pt,
      cap(if ko {"비트"} else {"Bit"}),
      cap(if ko {"한 칸의 길이 = 기호 사이 간격의 1/8"} else {"Lengths in eighths of the current gap"}))
    #v(3pt)
    #showrow(true)
    #v(5pt)
    #showrow(false)
    #v(7pt)
    #let key(color,str)=box[
      #box(width:8pt,height:8pt,radius:1.4pt,fill:color)
      #h(2pt)#text(font:sans,size:9pt,weight:500,fill:muted,str)
    ]
    #align(center)[
      #key(accent, if ko {"왼쪽 표지에 포함"} else {"Left marker"})
      #h(12pt)
      #key(light, if ko {"남은 부분"} else {"Remainder"})
      #h(12pt)
      #key(warm, if ko {"오른쪽 표지에 포함"} else {"Right marker"})
    ]
  ]
}

#let scoretable(lang) = {
  let ko = lang=="ko"
  let words = if ko {
    ("구간", "가능한 경우", "최댓값",
     "짧은 틈", "긴 틈", "한 표지의 양쪽 선택", "한 선택의 짧은 부분")
  } else {
    ("Location", "Possible bounds", "Largest",
     "Short gap", "Long gap", "Both choices at a marker", "Short part of one choice")
  }
  set text(font:sans,size:9.9pt)
  set par(justify:false)
  table(
    columns: (1.12fr,1.55fr,0.55fr),
    align: (left+horizon, center+horizon, right+horizon),
    stroke: (x,y)=>(bottom:0.4pt+rule),
    fill: (x,y)=>if y==0 {pale},
    inset: (x:7pt, y:6.5pt),
    ..words.slice(0,3).map(w=>text(weight:650,fill:accent,w)),
    words.at(3), [$5(2 times 41), 2 times 54, 2(4 times 41)$], [$410$],
    words.at(4), [$40 times 13, 8 times 54, 16(2 times 13)$], [$520$],
    words.at(5), [$9(41+13)$], [$486$],
    words.at(6), [$12 times 41, 40 times 13$], [$520$],
  )
}

#let pilottable(lang) = {
  let ko = lang=="ko"
  let headers = if ko {("형태","치환할 구절","숫자 0, 1, 2에 해당하는 연결어")} else {("Form","Selected word","Connectors for 0, 1, 2")}
  set text(font:sans, size:10pt)
  set par(justify:false)
  table(columns: (0.60fr,1.1fr,2fr),align: center+horizon,
    stroke:(x,y)=>(bottom:0.4pt+rule),fill:(x,y)=>if y==0 {pale},
    inset:(x:7pt,y:5pt),
    ..headers.map(w=>text(weight:650,fill:accent,w)),
    [I], [$0 thin 1^m thin 0$], [$emptyset, quad 1, quad 11$],
    [II], [$0 thin 1 thin 0^m thin 1 thin 0$], [$emptyset, quad 1, quad X$])
}

#let connector(lang) = {
  let ko = lang=="ko"
  let headers = if ko {("형태 II에서 두 사본 사이에 연결어가 있는 경우", "이진 입력", "X 치환 직후", "해당 블록 치환 직후")} else {("Two copies with an intervening connector in form II", "Binary input", "After creating X", "After the block step")}
  let copy=[$0 thin 1 thin 0^(m_i) thin 1 thin 0$]
  let stage(t)=text(font:sans,size:9.4pt,weight:540,fill:muted,t)
  let link(x)=box(fill:pale, radius:2pt, inset:(x:8pt,y:3pt),text(fill:accent,x))
  block(width:100%,inset:10pt,breakable:false,stroke:0.5pt+rule,radius:4pt)[
    #set par(justify:false)
    #text(font:sans,weight:650,size:10pt,fill:accent,headers.at(0))
    #v(3pt)
    #grid(
      columns:(1.3fr,1fr,1fr,1fr),row-gutter:5pt,column-gutter:3pt,
      align:(left+horizon,center+horizon,center+horizon,center+horizon),
      stage(headers.at(1)),copy,link([$0 thin 1^(m_0) thin 0$]),copy,
      stage(headers.at(2)),copy,link([$X$]),copy,
      stage(headers.at(3)),[$Y_i$],link([$X$]),[$Y_i$]
    )
  ]
}
