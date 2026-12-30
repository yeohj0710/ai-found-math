#import "style.typ": ink, muted, accent, pale, rule, sans
#let example(lang) = {
  let ko = lang == "ko"
  let tile(str) = {
    for c in str.clusters() {
      let active = "abcdef".contains(c)
      let variable = c == "X"
      let col = if active { accent } else if variable { ink } else { rgb("#e6eeef") }
      box(width: 14.2pt, height: 17pt, fill: col, radius: 1.8pt)[
        #align(center + horizon, text(font: sans, size: 10pt, weight: 600,
          fill: if active or variable { white } else { ink }, c))
      ]
      h(1pt)
    }
  }
  let caption(str) = text(font: sans, size: 9pt, weight: 600, fill: muted, str)
  block(width: 100%, breakable: false, inset: (x: 9pt, y: 9pt),
         stroke: 0.55pt + rule, radius: 3pt)[
    #set par(justify: false)
    #grid(columns: (1fr, 18pt, 0.67fr, auto),
      align: (left+horizon,center+horizon,left+horizon,center+horizon),
      row-gutter: 6pt, column-gutter: 3pt,
      caption(if ko {"치환 전"} else {"Before"}), [], caption(if ko {"치환 후"} else {"After"}),
      caption(if ko {"활성 조각 수 변화"} else {"Active change"}),
      tile("pabcdefqr"), [$arrow.r$], tile("pXqr"), [$-1$],
      tile("stuvabcdefwxyz"), [$arrow.r$], tile("stuvXwxyz"), [$+1$],
      caption(if ko {"추가한 규칙"} else {"New rule"}), [$X arrow.r$], tile("abcdef"), [$+1$],
    )
  ]
}

#let placements(lang) = {
  let ko = lang == "ko"
  let row(gap) = {
    for i in range(13) {
      let chosen = gap <= i and i < gap+8
      let col = if chosen {accent} else {rgb("#e3edee")}
      box(width: 13.5pt, height: 15pt, fill: col, radius: 1.6pt)[
        #align(center+horizon,text(font: sans, size: 9.4pt, weight: 600,
          fill: if chosen {white} else {ink}, "a"))
      ]
      h(1pt)
    }
  }
  let caption(s)=text(font:sans, size:9.5pt, weight:600, fill:muted, s)
  block(width:100%, breakable:false, inset:(x:10pt,y:8pt),
        stroke:0.55pt+rule, radius:3pt)[
    #set par(justify:false)
    #grid(columns:(1fr,auto,1fr), row-gutter:6pt,column-gutter:10pt,
      align:(left+horizon,left+horizon,center+horizon),
      caption(if ko {"왼쪽부터 치환"} else {"Left scan"}),row(0),[$X a^5$],
      caption(if ko {"가운데서 치환"} else {"Interior"}),row(2),[$a^2 X a^3$],
    )
  ]
}
