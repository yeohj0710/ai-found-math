from verify import solve
from math import sin,cos
from pathlib import Path
import os
os.chdir(Path(__file__).parent)
def fig(name,width,height,x0,x1,y0,y1,xt,yt,series,vertical=None):
    def X(x):return 52+(x-x0)/(x1-x0)*(width-84)
    def Y(y):return height-34-(y-y0)/(y1-y0)*(height-52)
    lines=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" font-family="New Computer Modern" font-size="16" fill="#000000">']
    for y in yt:
        lines.append(f'<path d="M52 {Y(y)}H{width-32}" stroke="#dddddd"/><text x="44" y="{Y(y)+5}" text-anchor="end">{y:g}</text>')
    for x in xt:
        lines.append(f'<text x="{X(x)}" y="{height-9}" text-anchor="middle">{x:g}</text>')
    if vertical:
        lines.append(f'<path d="M{X(vertical)} 12V{height-34}" stroke="#777777" stroke-dasharray="5 4"/>')
    for i,(f,lab,xlab,dy) in enumerate(series):
        color='#000000'
        dash=['','9 5','2.5 4.5'][i]
        xy=[]
        for j in range(401):
            x=x0+(x1-x0)*j/400
            xy.append(f'{X(x):.2f},{Y(f(x)):.2f}')
        lines.append(f'<polyline points="{" ".join(xy)}" fill="none" stroke="{color}" stroke-width="2.6"'+(f' stroke-dasharray="{dash}"' if dash else '')+'/>')
        lines.append(f'<circle cx="{X(xlab)}" cy="{Y(f(xlab))}" r="4.7" fill="{color}"/><text text-anchor="middle" x="{X(xlab)}" y="{Y(f(xlab))+dy}" font-weight="bold" fill="{color}">{lab}</text>')
    Path(name+'.svg').write_text("".join(lines)+'</svg>',encoding='utf8')
fig('gap',700,185,0,.16,50,90,[0,.04,.08,.12278,.16],[50,60,70,80,90],[(lambda x:solve(x)[3]*100,'q (%)',.04,-12),(lambda x:solve(x)[2]*100,'p (%)',.04,22)],.12277685854)
fig('reward',700,190,0,1,0,.48,[0,.2,.4,.6,.8,1],[0,.1,.2,.3,.4],[(lambda p:p*(1-p)**.5,'h = 0.5',2/3,-10),(lambda p:p*(1-p),'h = 1',.5,-10),(lambda p:p*(1-p)**2,'h = 2',1/3,22)])
