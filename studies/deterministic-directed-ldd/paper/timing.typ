#let chart = block(width:423pt,height:85pt,{
  set text(font:"Libertinus Serif",size:10.5pt,fill:rgb("#172738"))
  show math.equation: set text(font:"New Computer Modern Math",size:11pt)
  let start = 47pt
  let step = 23pt
  let at(x,y,body) = place(top+left,dx:x,dy:y,body)
  let mid(x,y,w,body) = at(x,y,box(width:w,align(center,body)))
  at(5pt,9pt,[$a_(v)(t)$])
  for (lo,hi,num) in ((0,5,1),(5,12,2),(12,16,3)) {
    let x = start + step*lo
    let w = step*(hi - lo)
    at(x+1pt,3pt,rect(width:w - 2pt,height:21pt,fill:rgb("#dcefed"),radius:1.4pt))
    mid(x,8pt,w,text(fill:rgb("#00596a"),weight:700)[#num])
  }
  for k in (5,12,16) {
    let x = start + k*step
    at(x,27pt,line(end:(0pt,42pt),stroke:(paint:rgb("#6c8691"),thickness:.7pt,dash:"dashed")))
  }
  at(13pt,35pt,[$t$])
  at(6pt,56pt,[$ell=2$])
  for i in range(16) {
    let x = start + i*step
    mid(x,34pt,step,[#i])
    let risk = (3,4,10,11,14,15).contains(i)
    let color = if risk {rgb("#b45222")} else {rgb("#e5eaee")}
    at(x+2pt,55pt,rect(width:step - 4pt,height:12pt,radius:1pt,fill:color))
  }
  for (i,j) in ((3,5),(10,12),(14,16)) {
    let x = start + i*step
    let w = step*(j - i)
    at(x+2pt,73pt,line(length:w - 4pt,stroke:1.2pt+rgb("#8e3f1b")))
  }
})

