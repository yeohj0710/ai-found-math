#let chart = block(width:435pt,height:122pt,{
  let ink=rgb("#172738")
  let teal=rgb("#00596a")
  let amber=rgb("#9f4710")
  let lite=rgb("#e1f1ef")
  let faint=rgb("#ebeff1")
  let thin=.65pt+rgb("#a6bfc1")
  set text(font:"Libertinus Serif",size:11pt,fill:ink)
  show math.equation: set text(font:"New Computer Modern Math",size:11.5pt)
  let at(x,y,b)=place(top+left,dx:x,dy:y,b)
  let mid(x,y,w,b)=at(x,y,box(width:w,align(center,b)))
  let arrow(x,y,xx,yy)={
    let l=calc.sqrt(calc.pow((xx - x)/1pt,2)+calc.pow((yy - y)/1pt,2))*1pt
    let u=(xx - x)/l
    let v=(yy - y)/l
    at(x+u*11pt,y+v*11pt,line(end:(u*(l - 23pt),v*(l - 23pt)),stroke:1.3pt+amber))
    at(xx - u*11pt,yy - v*11pt,polygon(fill:amber,(0pt,0pt),(-6pt*u+2.65pt*v,-6pt*v - 2.65pt*u),(-6pt*u - 2.65pt*v,-6pt*v+2.65pt*u)))
  }
  for (i,nodes) in ((1,((27pt,[$a$],true),(87pt,[$z$],false))),
                    (2,((27pt,[$a$],false),(57pt,[$b$],true))),
                    (3,((57pt,[$b$],false),(87pt,[$c$],true))),
                    (4,((27pt,[$a$],true),(87pt,[$c$],true)))) {
    let x=56pt+(i - 1)*107pt
    at(x - 43pt,8pt,rect(width:86pt,height:97pt,radius:7pt,fill:rgb("#f5f8f9"),stroke:thin))
    mid(x - 13pt,109pt,26pt,[$B_#i$])
    for (y,label,active) in nodes {
      at(x - 10pt,y - 10pt,circle(radius:10pt,fill:if active {lite} else {faint},stroke:if active {1pt+teal} else {thin}))
      mid(x - 10pt,y - 4pt,20pt,text(fill:if active {teal} else {ink},label))
    }
  }
  arrow(56pt,27pt,163pt,57pt)
  arrow(163pt,57pt,270pt,87pt)
  arrow(270pt,87pt,377pt,27pt)
  arrow(377pt,27pt,377pt,87pt)
})
