// Independent integer check of the global bound only. No floating point in bounds.
function verify(text) {
 const ok=x=>{if(!x)throw Error('검증 자료가 일치하지 않아요.')};
 const lines=text.trim().split(/\r?\n/), edges=[];let row=0,roots=0,leaves=0,dead=0,deepest=0;
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)edges.push([i,j]);
 const D=1n<<25n, Q=10n**26n,abs=x=>x<0n?-x:x;
 // For arguments k/D, cache strict upper approximations to Q*D*norm.
 const cache=new Map();
 function ordinate(k){
  if(cache.has(k))return cache.get(k);
  const a=Q*Q*(k*k+(D-k)*(D-k));
  let x=D*Q+1n;
  while(true){let y=(x+a/x)/2n;if(y>=x)break;x=y}
  ok(x*x<=a&&(x+1n)**2n>a);cache.set(k,x+1n);return x+1n
 }
 const seen=new Set();
 function tree(order,lo,hi,d){
  const [t,...rest]=lines[row++].trim().split(/\s+/);
  if(t==='S'){
   const k=Number(rest[0]);ok(rest.length===1&&Number.isInteger(k)&&k>=0&&k<36);
   let m=lo[k]===0n&&hi[k]===D?D*15n/32n:(lo[k]+hi[k])/2n;ok(lo[k]<m&&m<hi[k]);
   const h=hi.slice(),l=lo.slice();h[k]=l[k]=m;
   tree(order,lo,h,d+1);tree(order,l,hi,d+1);return
  }
  ok(t==='L'&&rest.length%2===0);leaves++;deepest=Math.max(deepest,d);
  const w=Array(108).fill(0n),c=Array(9).fill(0n),f=Array(18).fill(0n);
  for(let i=0;i<rest.length;i+=2){
    const k=Number(rest[i]),v=BigInt(rest[i+1]);ok(k>=0&&k<108&&Number.isInteger(k)&&v>=0n);w[k]=v
  }
  // Common denominator Q*D^2. The endpoints are dyadic.
  const T=Q*D*D;
  for(let k=0;k<36;k++){
    const [i,j]=edges[k],a=lo[k],b=hi[k],u=ordinate(a),v=ordinate(b);
    const ceil=x=>{let z=x*D/(b-a);return (z*(b-a)<x*D)?z+1n:z};
    const X=ceil(u*b-v*a),Y=ceil(v*(D-a)-u*(D-b));
    const W=w[3*k],U=w[3*k+1],V=w[3*k+2];
    const dx=W*X+Q*D*(b*V-a*U),dy=(W*Y+Q*D*((D-a)*U-(D-b)*V))*(order[i]<order[j]?1n:-1n);
    c[i]+=W*T;c[j]+=W*T;f[i]-=dx;f[j]+=dx;f[i+9]-=dy;f[j+9]+=dy
  }
  let rhs=0n;
  for(let i=0;i<18;i++){if(f[i]>0n)rhs+=f[i];c[i%9]+=abs(f[i])}
  ok(c.every(x=>x>0n));
  const denom=9n**9n*c.reduce((x,y)=>x*y,1n);
  ok(rhs**9n*10n**17n<10089181425n*denom);
  if(rhs**9n*10n**21n<100891813854800n*denom)dead++
 }
 while(row<lines.length){
  const order=lines[row++];ok([...order].sort().join('')==='012345678');roots++;
  let a=[...order].map(Number);
  for(let rep=0;rep<2;rep++){
    for(const v of [a,a.slice().reverse()]){
     seen.add(v.join(''));seen.add(v.map(x=>8-x).join(''))
    }
    let inv=[];a.forEach((x,i)=>inv[x]=i);a=inv
  }
  tree(order,Array(36).fill(0n),Array(36).fill(D),0)
 }
 ok(seen.size===362880);
 return {roots,leaves,dead,deepest}
}
if(typeof module!=='undefined'&&typeof require==='function'){
 module.exports=verify;
 if(require.main===module)console.log(verify(require('fs').readFileSync(__dirname+'/forest.txt','utf8')))
}
