#let ink = rgb("#182731")
#let muted = rgb("#495c64")
#let accent = rgb("#006b63")
#let shade = rgb("#eef6f4")
#let amber = rgb("#a55215")
#let rule = rgb("#b7cdca")
#let paper(ko: false, title: "", body) = {
  let family = if ko { ("Pretendard", "Libertinus Serif") } else { "Libertinus Serif" }
  let running = if ko { [방향 그래프의 최단 경로] } else { [Directed shortest paths] }
  let short = if ko { [거리순 재귀의 시간 하한] } else { [A lower bound for ordered recursion] }
  set document(title: title, author: "HyeongJun Yeo", date: none)
  set text(font: family, size: if ko { 10.35pt } else { 11.35pt }, fill: ink,
    lang: if ko { "ko" } else { "en" })
  set page(paper: "a4", margin: (top: 24mm, bottom: 23mm, x: 25mm),
    header: context {
      if counter(page).get().first() > 1 {
        text(size: 8.5pt, fill: muted, weight: 500)[#running #h(1fr) #short]
        v(2.8pt)
        line(length: 100%, stroke: .52pt + rule)
      }
    },
    footer: context {
      line(length: 100%, stroke: .52pt + rule)
      v(3pt)
      text(size: 8.7pt, fill: muted)[HyeongJun Yeo #h(1fr) #counter(page).display("1")]
    })
  set par(leading: if ko { 0.78em } else { 0.66em }, spacing: if ko { .87em } else { .8em },
    justify: true)
  set heading(numbering: "1.1")
  show heading.where(level: 1): it => {
    set text(weight: 750, size: if ko { 17pt } else { 17.5pt })
    block(above: 1.0em, below: .76em, sticky: true)[#text(fill: accent)[#counter(heading).display("1")]#h(9pt)#it.body]
  }
  show heading.where(level: 2): it => {
    set text(weight: 700, size: if ko { 12pt } else { 13.15pt }, fill: accent)
    block(above: 1.12em, below: .5em, sticky: true)[#it.body]
  }
  show math.equation.where(block: true): set block(above: .72em, below: .72em, breakable: false)
  set list(indent: 0pt, body-indent: 6pt, spacing: .65em, marker: text(fill: accent)[•])
  set enum(indent: 0pt, body-indent: 5pt, spacing: .58em)
  set table(stroke: none, inset: (x: 6pt, y: 6.25pt), align: left + horizon)
  show raw: set text(size: .87em)
  body
}
#let byline = [HyeongJun Yeo, College of Pharmacy, Yonsei University.]
#let opening(ko: false, head, abstract) = {
  set par(justify: false)
  block(above: 0pt, below: 6pt)[
    #text(size: if ko { 24pt } else { 24.5pt }, weight: 800)[#head]
  ]
  v(3.5pt)
  text(size: if ko { 10pt } else { 11.25pt }, weight: 500, fill: muted)[#byline]
  v(12pt)
  block(fill: shade, width: 100%, inset: (x: 13pt, y: 11pt),
        stroke: (left: 2.25pt + accent))[
    #set par(justify: true)
    #text(weight: 700, fill: accent)[#if ko { [요약] } else { [Abstract] }]
    #h(3pt)#abstract
  ]
}
#let boxthm(name, body) = block(width: 100%, inset: (x: 12pt, y: 10pt),
    fill: shade, stroke: (left: 2.25pt + accent), breakable: false)[
  #text(weight: 750, fill: accent, name) #h(3pt) #body
]
#let tag(body) = text(weight: 700, fill: accent, body)
#let note(body) = text(size: 0.91em, fill: muted, body)
#let refn(n) = link(label("bib" + str(n)), text(fill: accent)[#str("[")#n#str("]")])
#let logp = math.op("log", limits: false)
#let bigO = math.op("O", limits: false)

