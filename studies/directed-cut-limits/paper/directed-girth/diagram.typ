#let picture() = {
  let dark = rgb("#193951")
  let teal = rgb("#146c65")
  let fire = rgb("#ac421d")
  let slate = rgb("#7b91a5")
  let put(x,y,z) = place(top+left,dx:x*1pt,dy:y*1pt,z)
  let point(x,y,c,r:3.4) = put(x - r,y - r,circle(radius:r*1pt,fill:c,stroke:.7pt+white))
  let seg(a,b,c,d,col,w) = put(0,0,line(start:(a*1pt,b*1pt),end:(c*1pt,d*1pt),stroke:w*1pt+col))
  let edge(p,q,col,both:false,w:1.15) = {
    let (a,b) = p
    let (u,v) = q
    let z = calc.sqrt(calc.pow(a - u,2)+calc.pow(b - v,2))
    let x = (u - a)/z
    let y = (v - b)/z
    seg(a,b,u,v,col,w)
    let arrow(s) = {
      let r = if s==1 {z - 4.7} else {4.7}
      for j in (-1,1) {
        seg(a+x*r,b+y*r,a+x*(r - s*4.1)+j*y*1.9,b+y*(r - s*4.1)-j*x*1.9,col,w)
      }
    }
    arrow(1)
    if both {arrow(-1)}
  }
  let label(x,y,z) = put(x - 25,y,box(width:50pt,align(center,z)))
  box(width:422pt,height:151pt,radius:5pt,fill:rgb("#f2f6f8"))[
    #set text(font:"New Computer Modern Math",size:10.4pt,fill:dark)
    #put(0,0,line(start:(209pt,10pt),end:(209pt,140pt),stroke:.8pt+rgb("#c6d4df")))
    #put(12,12,$A$)
    #put(221,12,$B$)
    #let xyz(i) = (34+94*calc.rem(i,2)+39*calc.floor(i/4),50+58*calc.rem(calc.floor(i/2),2) - 28*calc.floor(i/4))
    #for i in range(8) {
      for j in (4,2,1) {
        if calc.rem(calc.floor(i/j),2)==0 {
          edge(xyz(i),xyz(i+j),if j==1 {fire} else {slate},both:true,w:if j==1 {1.4} else {.94})
        }
      }
    }
    #for i in range(8) {
      let (a,b)=xyz(i)
      point(a,b,if calc.even(i) {dark} else {teal},r:4.3)
    }
    #let ring(i) = {
      let theta = -90deg + i*45deg
      (311+67*calc.cos(theta),63+46*calc.sin(theta))
    }
    #for j in (2,1) {
      for i in range(8) {
        edge(ring(i),ring(calc.rem(i+j,8)),if i+j>=8 {fire} else if j==2 {slate} else {teal},w:if i+j>=8 {1.7} else {1.0})
      }
    }
    #for i in range(8) {
      let (x,y) = ring(i)
      point(x,y,dark,r:3.65)
    }
    #label(311,3,$0$)
    #label(258,13,$W-1$)
    #label(370,16,$1$)
    #label(389,60,$2$)
    #label(311,59,$+1, +2$)
    #put(0,126,box(width:209pt,align(center,$Omega((V' ln n)/(W J))$)))
    #put(210,126,box(width:211pt,align(center,$O(V'/(W J))$)))
  ]
}
