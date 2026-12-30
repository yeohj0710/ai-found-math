#let chart = block(width:435pt,height:139pt,{
  let ink = rgb("#172738")
  let teal = rgb("#00596a")
  let gold = rgb("#8c4614")
  let stroke = .65pt+rgb("#93a8b1")
  set text(font:"Libertinus Serif",size:10.5pt,fill:ink)
  show math.equation: set text(font:"New Computer Modern Math",size:11.1pt)
  let at(x,y,body) = place(top+left,dx:x,dy:y,body)
  let mid(x,y,w,body) = at(x,y,box(width:w,align(center,body)))
  at(26pt,8pt,rect(width:129pt,height:108pt,fill:rgb("#e9eef2"),stroke:stroke))
  at(26pt,38pt,rect(width:78pt,height:78pt,fill:rgb("#ffebd9")))
  at(26pt,38pt,polygon(fill:rgb("#cceae7"),(0pt,0pt),(78pt,78pt),(0pt,78pt)))
  at(26pt,38pt,line(end:(78pt,78pt),stroke:.85pt+teal))
  at(26pt,38pt,line(length:78pt,stroke:stroke))
  at(104pt,8pt,line(end:(0pt,108pt),stroke:stroke))
  at(5pt,8pt,[$y/r$])
  at(15pt,34pt,[$1$])
  at(18pt,119pt,[$0$])
  at(100pt,119pt,[$1$])
  at(143pt,119pt,[$x/r$])
  at(24pt,114pt,circle(radius:2pt,fill:teal))
  at(37pt,89pt,text(fill:teal)[$K'$])
  at(67pt,50pt,text(fill:gold)[$S'∖ K'$])
  at(60pt,18pt,[$B$])
  at(126pt,58pt,[$A$])
  at(184pt,9pt,[$M=max(x,y)$])
  let w = 23.8pt
  let x0 = 190pt
  at(x0,106pt,line(length:10*w,stroke:stroke))
  for j in (0,2,4,6,8,10) {
    let x=x0+j*w
    at(x,103pt,line(end:(0pt,6pt),stroke:stroke))
    mid(x - 7pt,112pt,14pt,[#j])
  }
  at(388pt,124pt,[$M slash a_i$])
  for (lo,hi,y,txt) in ((.5,2,42pt,[$a_i ≤ r < 2a_i$]), (4,9,84pt,[$8a_i ≤ r < 9a_i$])) {
    let x=x0+lo*w
    at(x,y,line(length:(hi - lo)*w,stroke:2pt+gold))
    for t in (lo,hi) {
      at(x0+t*w - 2pt,y - 2pt,circle(radius:2pt,fill:white,stroke:.9pt+gold))
      let dy=if t==.5 {21pt} else {4pt}
      at(x0+t*w,y+dy,line(end:(0pt,103pt - y - dy),stroke:(paint:rgb("#b7bfc8"),thickness:.5pt,dash:"dashed")))
    }
    at(x,y - 18pt,txt)
  }
  mid(x0+.5*w - 10pt,50pt,20pt,[$1 slash 2$])
  mid(x0+9*w - 5pt,70pt,11pt,[$9$])
})
