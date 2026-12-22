// Recheck the nine-disk example and the quarter-turn reduction with integers.
// Different box order, scale and product bounds from quarter.py.
function auditNine(witness) {
 const ok=x=>{if(!x)throw Error('검증 실패')};
 const unit=10n**11n;
 function decimal(s){ok(/^0\.\d{11}$/.test(s));return BigInt(s.slice(2))}
 const q=witness.trim().split(/\r?\n/).map(row=>row.split(/\s+/).map(decimal));
 ok(q.length===9);
 let product=1n;
 q.forEach(([x,y,r],i)=>{
  ok(q[i].length===3&&r>0n&&r<=x&&r<=y&&x+r<=unit&&y+r<=unit);
  q.slice(0,i).forEach(([a,b,s])=>ok((x-a)**2n+(y-b)**2n>=(r+s)**2n));
  product*=r
 });
 ok(product*6n**9n*10000n>10167n*unit**9n);
 const B=1n<<34n,H=B/2n;
 function up(t){
    let a=B;
    for(;;){let b=(a+t/a)/2n;if(b>=a)break;a=b}
    ok(a*a<=t&&(a+1n)**2n>t);return a+1n
 }
 const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
 const sq=(l,r)=>max(l*l,r*r);
 let nodes=0,accepted=0;
 function walk(lo,hi,d){
    ok(++nodes<2000000);
    // No ordering imposed between orbits.
    const [x,y,u,v,c]=lo,[X,Y,U,V,C]=hi;
    if(y>X||v>U)return;
    const R=up(X*X+Y*Y),S=up(U*U+V*V);
    const r=min(H-x,R-c),s=min(H-u,S-c);
    if(r<=0n||s<=0n)return;
    const L=up(min(sq(X-u,U-x)+(Y+V)**2n,sq(X-v,V-x)+sq(Y-u,U-y)));
    const m=min(4n*r*s,L*L);
    if(m**4n*C*6n**9n<256n*B**9n)return;
    const close=(a,b)=>1000n*a>=324n*B&&1000n*b<=343n*B;
    if(close(x,X)&&close(u,U)&&3000n*C<=530n*B&&
       (1000n*y>=324n*B&&1000n*V<=10n*B||1000n*v>=324n*B&&1000n*Y<=10n*B)&&
       (157n*max(r,s))**4n*C*6n**9n<1000n**4n*B**5n){accepted++;return}
    const k=[4,1,3,2,0][d%5],m0=(lo[k]+hi[k])/2n;
    ok(lo[k]<m0&&m0<hi[k]);
    const a=lo.slice(),b=hi.slice();a[k]=b[k]=m0;
    walk(lo,b,d+1);walk(a,hi,d+1)
 }
 walk(Array(5).fill(0n),Array(5).fill(H),0);
 ok(accepted>0);
 return {nodes,accepted}
}
if(typeof module!=='undefined'&&typeof require==='function'){
 module.exports=auditNine;
 if(require.main===module)console.log(auditNine(require('fs').readFileSync(__dirname+'/nine.txt','utf8')))
}