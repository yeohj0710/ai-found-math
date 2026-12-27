#let ink = rgb("#18212b")
#let accent = rgb("#135c5b")
#let muted = rgb("#425667")
#let rule = rgb("#b5c7c7")
#let tint = rgb("#f2f7f6")
#let latin = "New Computer Modern"
#let korean-font = "Pretendard"
#let formula-font = "New Computer Modern Math"

#let article(korean: false, title: "", short: "", body) = {
  let local(en, ko) = if korean { ko } else { en }
  let roman = local((latin,), (korean-font, latin))
  set document(title: title, author: "HyeongJun Yeo", date: none)
  set page(
    paper: "a4",
    margin: (x: 27.5mm, top: 27.5mm, bottom: 27.5mm),
    header-ascent: 7.5mm, footer-descent: 8mm,
    header: context if counter(page).get().first() > 1 {
      set text(font: roman, size: 9pt, fill: muted)
      block(width: 100%, below: 0pt, inset: (bottom: 4pt),
        stroke: (bottom: .45pt + rule))[HyeongJun Yeo #h(1fr)#short]
    },
    footer: context {
      set text(font: roman, size: 9pt, fill: muted)
      align(center, counter(page).display())
    },
  )
  set text(font: roman, lang: local("en", "ko"), size: local(11.55pt, 10.5pt),
    fill: ink, hyphenate: local(true, false),
    costs: (runt: 350%, widow: 400%, orphan: 400%, hyphenation: 200%))
  set par(leading: local(.68em, .84em), spacing: local(1.02em, 1.04em),
    justify: true, linebreaks: "optimized")
  show math.equation: set text(font: formula-font, size: local(1em, 1.06em))
  show math.equation.where(block: true): set block(above: .85em, below: .85em)
  show math.equation.where(block: false): eq => box(eq)
  show heading: set text(font: roman, fill: ink)
  show heading.where(level: 1): it => block(width: 100%, above: 1.25em, below: .92em,
    sticky: true)[#set par(justify: false, leading: .47em)
    #text(size: local(16pt, 15.2pt), weight: 700, it.body)]
  show heading.where(level: 2): it => block(above: 1em, below: .57em, sticky: true)[
    #set par(justify: false)
    #text(size: local(12.5pt, 11.8pt), weight: 650, fill: accent, it.body)]
  show link: set text(fill: accent)
  if korean {
    show regex("[0-9A-Za-z가-힣]+[가-힣]+[0-9A-Za-z가-힣]*[,.!?]?"): node => box(node)
    body
  } else {
    body
  }
}

#let front(korean: false, body) = {
  set par(justify: false, leading: .52em)
  block(width: 100%, above: 0pt, below: 1.25em)[
    #text(size: if korean { 21pt } else { 23pt }, weight: 700, body)
    #v(.75em)
    #text(size: 12pt, weight: 600)[HyeongJun Yeo]
    #v(.12em)
    #text(size: 10.4pt, fill: muted)[College of Pharmacy, Yonsei University]
    #v(.37em)
    #line(length: 100%, stroke: .8pt + accent)
  ]
}

#let tag(n) = box[#text(fill: accent, weight: 700)[#n]#h(.56em)]
#let num(n) = box[#text(fill: accent)[(#n)]]
#let citekey(n) = box[#text(fill: accent)[\[#n\]]]
#let lead(label) = [#text(weight: 700, fill: accent)[#label]#h(.48em)]
#let panel(body) = block(width: 100%, above: 1.1em, below: 1em,
  inset: (left: 12pt, right: 11pt, y: 8pt), fill: tint,
  stroke: (left: 1.5pt + accent), breakable: false, body)
#let display(n, formula) = block(width: 100%, above: .93em, below: .93em,
  grid(columns: (1fr, auto, 1fr), align: (left + horizon, center + horizon, right + horizon),
    [], formula, num(n)))
#let small(body) = text(size: .92em, fill: muted, body)
#let sq = box(stroke: .65pt + ink, height: .59em, width: .59em, baseline: 0pt)
#let endproof = [#h(1fr)#sq]
