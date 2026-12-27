#let ink = rgb("#182a37")
#let accent = rgb("#08665e")
#let muted = rgb("#466071")
#let pale = rgb("#f0f6f5")
#let rule = rgb("#c2d3d3")
#let sans = "Pretendard"
#let E = math.bb("E")
#let Pr = math.bb("P")
#let Var = math.op("Var")
#let Cov = math.op("Cov")
#let tr = math.op("tr")
#let avg = math.op("avg", limits: true)
#let FDR = math.op("FDR")
#let FDP = math.op("FDP")
#let BH = math.op("BH")
#let id = math.bold("1")
#let eq(no, body) = {
  set math.equation(numbering: (..) => [(#no)])
  body
}
#let note(body) = block(width: 100%, inset: (x: 11pt, y: 8pt),
  fill: pale, stroke: (left: 1.8pt + accent), body)
#let mark(body) = text(font: sans, size: 0.95em, weight: 700, fill: accent, body)
#let entry(label, body, linktext, url) = block(
  width: 100%, breakable: false, above: 6pt, below: 5pt,
  grid(columns: (2.7em,1fr), [#mark[\[#label\]]], [#body #link(url)[#text(fill: accent)[#linktext]]])
)
#let article(lang: "en", title: "", short: "", body) = {
  let ko = lang == "ko"
  set document(title: title, author: "HyeongJun Yeo", date: none)
  set page(paper: "a4", margin: (x: 22.5mm, top: 23mm, bottom: 22mm),
    header: context {
      set text(font: sans, size: 8.4pt, fill: muted, weight: 600)
      grid(columns: (1fr, auto),
        [#text(weight: 700, fill: accent)[#if ko [다중검정] else [MULTIPLE TESTING]]],
        [#short])
      v(4pt)
      line(length: 100%, stroke: 0.55pt + rule)
    },
    footer: context {
      set text(font: sans, size: 8.5pt, fill: muted, weight: 500)
      line(length: 100%, stroke: 0.5pt + rule)
      v(4pt)
      [HyeongJun Yeo #h(1fr) #counter(page).display("1 / 1", both: true)]
    })
  set text(font: if ko { (sans,"Libertinus Serif") } else { ("Libertinus Serif",sans) },
    size: if ko { 10.1pt } else { 11.3pt }, lang: lang, fill: ink, hyphenate: not ko)
  set par(justify: true, leading: if ko { 0.65em } else { 0.53em },
    spacing: if ko { 0.78em } else { 0.7em })
  show math.equation: set text(font: "New Computer Modern Math", size: if ko { 10.6pt } else { 10.85pt })
  show math.equation.where(block: true): set block(above: 6.2pt, below: 6.2pt)
  show strong: it => text(weight: 700, it.body)
  show heading.where(level: 1): it => block(above: 14pt, below: 7pt, sticky: true)[
    #set text(font: sans, weight: 800, size: if ko { 14.1pt } else { 14.4pt }, fill: ink)
    #it.body
  ]
  show heading.where(level: 2): it => block(above: 10pt, below: 5pt, sticky: true)[
    #set text(font: sans, weight: 700, size: if ko { 11.2pt } else { 11.4pt }, fill: accent)
    #it.body
  ]
  block(below: 9pt)[
    #set par(leading: 0.29em, justify: false)
    #text(font: sans, weight: 800, size: if ko { 21pt } else { 22pt }, fill: ink)[#title]
  ]
  block(above: 0pt, below: 13pt)[
    #text(font: sans, size: 10pt, weight: 500, fill: muted)[HyeongJun Yeo, College of Pharmacy, Yonsei University]
  ]
  body
}