#let navy = rgb("#102f46")
#let ink = rgb("#192e3b")
#let accent = rgb("#067065")
#let pale = rgb("#edf7f5")
#let grey = rgb("#536e7f")
#let cream = rgb("#f6f8fa")
#let author = "HyeongJun Yeo, College of Pharmacy, Yonsei University"
#let doc(body, ko: false, title: "") = {
  set document(title: title, author: author, date: datetime(year: 2026, month: 12, day: 26), keywords: ("Lonely runner conjecture", "integer speeds", "signed residues"))
  set page(paper: "a4", margin: (left: 20mm,right: 20mm,top: 22mm,bottom: 21mm),
    header: context [
      #set text(font: "Libertinus Serif", size: 8.5pt, fill: grey)
      #smallcaps[Number theory] #h(7pt) / #h(7pt) Lonely runners #h(1fr) #text(fill: accent,weight:"bold")[HJ Yeo] #h(6pt) 2026
      #v(-4pt)
      #line(length:100%,stroke:0.45pt+rgb("#c7d5dc"))
    ],
    footer: context [
      #set text(size:8.4pt, fill:grey)
      #if ko [외로운 달리기 선수 추측의 속도 상한] else [Height bounds for the lonely runner conjecture]
      #h(1fr) #text(fill:navy,weight:"bold")[#counter(page).display()] #h(2pt) / #h(2pt) #counter(page).final().first()
    ])
  set text(lang: if ko {"ko"} else {"en"}, font: if ko {("Pretendard","Libertinus Serif")} else {("Libertinus Serif","New Computer Modern")}, size: if ko {11.15pt} else {11.9pt}, fill: ink, hyphenate: false)
  set par(justify:false, leading: if ko {.87em} else {.75em}, spacing: 1.02em)
  set heading(numbering: none)
  show heading.where(level:1): it => block(above: 0pt, below: 12pt, text(size: 19.5pt, weight: if ko {800} else {700}, fill: navy, it.body))
  show heading.where(level:2): it => block(above: 13pt, below: 5pt, text(size: if ko {12.3pt} else {13.4pt}, weight: 700, fill: accent, it.body))
  show math.equation.where(block:true): it => block(above: .64em, below: .64em, width: 100%, align(center,it))
  show math.equation: set text(font:"New Computer Modern Math", size: if ko {11.3pt} else {11.5pt})
  show raw: set text(size:.87em,fill:navy)
  show strong: set text(weight:700,fill:navy)
  show link: set text(fill: accent)
  set table(stroke: none, inset: (x: 7pt, y: 6pt), align: (x,y)=> if x==0 {left+horizon} else {center+horizon}, fill: (_,y)=> if y==0 {navy} else if calc.odd(y) {cream} else {white})
  show table.cell.where(y:0): set text(fill:white,weight:700)
  body
}
#let key(body) = block(fill:pale, stroke:(left:2.2pt+accent), width:100%, inset:(x:12pt,y:9pt),radius:1.5pt,above:9pt,below:9pt,body)
#let strip(body) = block(width:100%,below:9pt,text(font:"Libertinus Serif", weight:700, tracking:1pt, size:9pt,fill:accent,body))
#let sec(n, body) = {
  pagebreak()
  strip(n)
  heading(level:1,body)
}
#let note(body) = block(above: 7pt, below: 7pt, text(size:.89em,fill:grey,body))
