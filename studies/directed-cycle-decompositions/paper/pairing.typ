#let pairing = {
  let ink = rgb("#182732")
  let red = rgb("#b44b26")
  let blue = rgb("#0b6597")
  let green = rgb("#00685f")
  let shift(x,y,body)=place(top+left,dx:x*1pt,dy:y*1pt,body)
  let label(x,y,t,c:ink,w:60) = shift(x - w/2,y - 10,box(width:w*1pt,height:20pt,
    align(center+horizon,text(size:11pt,fill:c,t))))
  let dot(x,y,r,c)=shift(x - r,y - r,circle(radius:r*1pt,fill:c))
  let edge(x,y,u,v,c) = {
    let a=calc.atan2(u - x,v - y)
    let l=calc.sqrt((u - x)*(u - x)+(v - y)*(v - y))
    shift(x,y,rotate(a,origin:left+top,box(width:l*1pt,height:1pt,{
      place(top+left,line(length:(l - 5)*1pt,stroke:1.65pt+c))
      place(top+left,dx:(l - 7)*1pt,dy:-3.6pt, polygon(fill:c,(0pt,0pt),(8pt,3.6pt),(0pt,7.2pt)))
    })))
  }
  block(width:450pt,height:141pt,{
    shift(124,8,rect(width:202pt,height:125pt,fill:rgb("#edf6f4"),radius:10pt))
    let x=162
    let y=288
    let a=44
    let b=99
    label(x,24,[$(i,0)$])
    label(y,24,[$(i,1)$])
    label(x,119,[$(j,1)$])
    label(y,119,[$(j,0)$])
    edge(x+7,a,y - 8,a,red)
    edge(y,a+7,y,b - 8,blue)
    edge(y - 7,b,x+8,b,red)
    edge(x,b - 7,x,a+8,blue)
    label(225,71,[$v_i=v_j$],c:green)
    for u in (x,y) {for z in (a,b) { dot(u,z,4.2,ink) }}
    edge(31,a,x - 8,a,red)
    edge(y+7,a,418,a,red)
    edge(31,b,x - 8,b,blue)
    edge(y+7,b,418,b,blue)
    label(71,25,[$(i-1,1)$],c:red)
    label(379,25,[$(i+1,0)$],c:red)
    label(71,118,[$(sigma(j-1),0)$],c:blue,w:105)
    label(379,118,[$(i+1,1)$],c:blue)
  })
}
#if sys.inputs.at("standalone",default:"0")=="1" {
  set page(width:450pt,height:141pt,margin:0pt)
  set text(font:"Libertinus Serif")
  pairing
}
