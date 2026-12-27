#let blue = rgb("#174f70")
#let green = rgb("#006857")
#let ink = rgb("#192a37")
#let muted = rgb("#526372")
#let pale = rgb("#f0f5f7")
#let line-color = rgb("#cad7dd")
#let sans = "Pretendard"
#let author = "HyeongJun Yeo, College of Pharmacy, Yonsei University"
#let style(lang, title, short, body) = {
  let ko = lang == "ko"
  set document(title: title, author: author, date: none)
  set text(lang: lang, font: if ko { sans } else { "Libertinus Serif" },
     size: if ko { 11.5pt } else { 12pt }, fill: ink, hyphenate: not ko)
  set page(paper: "a4", margin: (x: 23mm, top: 22mm, bottom: 21mm),
    header: context {
      set text(font: sans, size: 8.5pt, weight: 500, fill: muted)
      if counter(page).get().first() > 1 {
        grid(columns: (1fr,auto), short, [HyeongJun Yeo])
        v(2pt)
        line(length: 100%, stroke: 0.6pt+line-color)
      }
    },
    footer: context {
      set text(font: sans, size: 8pt, weight: 500, fill: muted)
      align(center, [#counter(page).display() / #counter(page).final().first()])
    })
  set par(justify: true, leading: if ko { 1.09em } else { 0.92em },
          first-line-indent: 0pt, spacing: if ko { 1.12em } else { 1.1em })
  set block(above: 0.8em, below: 0.8em)
  show math.equation: set text(font: "New Computer Modern Math",
    size: if ko { 11.7pt } else { 11.6pt })
  show math.equation.where(block: true): set block(above: 0.88em,below: 0.88em)
  show raw: set text(font: "DejaVu Sans Mono", size: if ko { 10.1pt } else { 9.45pt })
  show link: set text(fill: blue)
  show strong: set text(weight: 700)
  show heading.where(level: 1): it => block(above: 1.2em, below: 0.8em, sticky: true)[
    #text(font: sans, weight: 700, size: if ko { 17pt } else { 16pt }, fill: blue, it.body)]
  show heading.where(level: 2): it => block(above: 1em, below: 0.6em, sticky: true)[
    #text(font: sans, weight: 600, size: if ko { 12.5pt } else { 12pt }, fill: ink, it.body)]
  body
}
#let cover(title, subject) = {
  set text(font: sans)
  set par(justify: false, leading: 0.6em)
  text(fill: green, weight: 600, size: 10pt, subject)
  v(7pt)
  block(width: 100%)[#text(size: 24pt, weight: 800, fill: ink, title)]
  v(5pt)
  text(fill: muted, size: 10pt, weight: 500, author)
  v(6pt)
  line(length: 100%, stroke: 1.2pt+blue)
  v(2pt)
}
#let highlight(body) = block(inset: (left: 11pt, right: 9pt, y: 8pt),
  width: 100%, fill: pale, stroke: (left: 2pt+green), breakable: false, body)
#let data(columns, ..parts) = {
  set par(justify: false, leading: 0.5em)
  set text(font: sans, size: 10pt, weight: 400)
  show table.cell.where(y: 0): set text(font: sans, weight: 600, fill: blue)
  table(columns: columns, inset: (x: 7pt, y: 5pt), align: left+horizon,
    stroke: (x,y) => (bottom: 0.5pt+line-color),
    fill: (x,y) => if y == 0 { pale }, ..parts)
}
#let refs(data) = {
  set text(size: 9.8pt)
  set par(justify: false, spacing: 5pt, leading: 0.55em)
  for (i, item) in data.enumerate() {
    grid(columns: (18pt, 1fr), [\[#(i+1)\]], item)
    v(2pt)
  }
}
