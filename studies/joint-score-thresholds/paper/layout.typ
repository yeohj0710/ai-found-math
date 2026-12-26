#let ink = rgb("#172935")
#let sea = rgb("#006b60")
#let slate = rgb("#455d6c")
#let pale = rgb("#ecf5f3")
#let linecolor = rgb("#c4d3d5")
#let author = "HyeongJun Yeo, College of Pharmacy, Yonsei University"
#let sans = ("Pretendard", "Arial", "Libertinus Serif")
#let style(ko, title, body) = {
  set document(title: title, author: author, date: datetime(year: 2026, month: 12, day: 26))
  set page(paper: "a4", margin: (x: 20mm, top: 23mm, bottom: 20mm),
    header: block(width: 100%)[
      #set text(font: sans, size: 8pt, weight: 600, fill: slate, tracking: .6pt)
      FORECAST EVALUATION #h(1fr) 26 DEC 2026
      #v(2pt)
      #line(length: 100%, stroke: 0.6pt + linecolor)
    ],
    footer: context [
      #set text(font: sans, size: 8pt, fill: slate)
      #line(length: 100%, stroke: 0.6pt + linecolor)
      #v(2pt)
      #if ko [공통 채점법과 동시 순위 변화] else [One scoring rule for several rivals]
      #h(1fr) #counter(page).display("1 / 1", both: true)
    ])
  set text(lang: if ko {"ko"} else {"en"}, font: if ko {sans} else {("Libertinus Serif","Pretendard")}, fill: ink, size: if ko {10.3pt} else {11.7pt})
  set par(leading: if ko {.71em} else {.65em}, spacing: .9em, justify: false)
  show heading: it => block(above: 13pt, below: 6.3pt)[#text(font: sans, fill: if it.level == 1 {ink} else {sea}, size: if it.level == 1 {19pt} else {12.7pt}, weight: 700, it.body)]
  show link: set text(fill: sea)
  body
}
#let tag(a) = block(below: 6pt)[#text(font: sans, weight: 700, size: 9pt, fill: sea, tracking: 1pt, a)]
#let head(ko, a) = [
  #tag(if ko [연구 논문   /   예측 채점] else [RESEARCH ARTICLE   /   FORECAST SCORING])
  #block(above: 5pt, below: 12pt)[#set par(leading: .42em)
  #text(font: sans, size: 24.5pt, weight: 750, a)]
  #text(font: sans, size: 10pt, fill: slate, author)
  #v(6pt)
]
#let note(it) = block(width: 100%, inset: (x: 11pt, y: 10pt), fill: pale, stroke: (left: 2.4pt + sea), above: 9pt, below: 9pt, it)
#let small(it) = block(above: 4pt, below: 5pt)[#set text(font: sans, size: 9pt, fill: slate)
  #set par(leading: .59em)
  #it]
#let tab(cols, ..xs) = block(above: 7pt, below: 7pt)[
  #set text(font: sans, size: 9.15pt)
  #set par(leading: .49em)
  #show table.cell.where(y: 0): set text(weight: 700, fill: white)
  #table(columns: cols, inset: (x:5pt, y:5pt),
  align: (x,y) => if x == 0 {left} else {right},
  fill: (x,y) => if y==0 {sea} else if calc.odd(y) {rgb("#f1f5f6")} else {white},
  stroke: (left: none, right: none, top: none, bottom: .4pt+linecolor), ..xs)
]
#let section(n, en, ko, kor) = [#tag(n)
  #heading(level: 1, if kor {ko} else {en})]
