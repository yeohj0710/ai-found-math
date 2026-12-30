#import "layout.typ": dark, soft, sea, amber, linecolor, fonts
#let example(ko:false) = {
  set text(font:fonts(ko),size:10.6pt,fill:dark)
  set par(justify:false,leading:.48em)
  let tr(a,b) = if ko {a} else {b}
  let pos(x,y,body) = place(top+left,dx:x*1pt,dy:y*1pt,body)
  let mark(x,y,w,body) = pos(x,y,block(width:w*1pt,align(center,body)))
  let rule(x,y,b,d,c) = pos(x,y,line(end:(b*1pt,d*1pt),stroke:1.08pt+c))
  let arrow(x,y,b,d,c) = {
    let len=calc.sqrt(b*b+d*d)
    let u=b/len
    let v=d/len
    rule(x,y,b,d,c)
    rule(x+b,y+d,-5.7*u - 3.2*v,-5.7*v+3.2*u,c)
    rule(x+b,y+d,-5.7*u + 3.2*v,-5.7*v - 3.2*u,c)
  }
  let point(x,y,name,c) = {
    pos(x - 12,y - 12,circle(radius:12pt,stroke:1pt+c,fill:white))
    mark(x - 12,y - 5.7,24,text(fill:c,size:12pt,weight:680,name))
  }
  let cost(x,y,value,c) = mark(x - 10,y - 5,20,text(size:10.6pt,fill:c,weight:700,value))
  block(width:448pt,height:191pt,fill:rgb("#f3f7f8"),radius:5pt)[
    #mark(3,10,442,text(fill:dark,weight:690,size:11pt,tr([상한 7로 함께 처리한 두 정점의 실제 병목값],[Two vertices removed under the common upper bound 7])))
    #pos(120,33,rect(width:255pt,height:55pt,fill:rgb("#dcedeb"),radius:8pt))
    #arrow(55,85,83,-22,sea)
    #arrow(55,96,83,22,amber)
    #arrow(162,60,76,0,sea)
    #arrow(160,115,80,-48,amber)
    #arrow(262,55,78,0,sea)
    #arrow(340,66,-78,0,sea)
    #arrow(364,60,43,0,soft)
    #for (x,y,name,c) in ((42,90,[s],dark),(150,60,[b],sea),(150,121,[r],amber),(250,60,[a],sea),(352,60,[c],sea),(420,60,[x],soft)){
      point(x,y,name,c)
    }
    #for (x,y,n,c) in ((95,63,[3],sea),(94,116,[4],amber),(199,49,[5],sea),(206,102,[7],amber),(301,44,[4],sea),(301,77,[1],sea),(386,48,[12],soft)){
      cost(x,y,n,c)
    }
    #mark(231,96,146,text(size:9.5pt,weight:640,fill:sea,tr([보류한 집합], [Hidden group])))
    #mark(3,146,442,text(size:10.7pt,weight:675,fill:amber,tr([먼저 처리한 경로   s → r → a → c     최댓값 7],[Earlier route   s → r → a → c     maximum 7])))
    #mark(3,167,442,text(size:10.7pt,weight:675,fill:sea,tr([복원한 경로   s → b → a → c     최댓값 5],[Recovered route   s → b → a → c     maximum 5])))
  ]
}
