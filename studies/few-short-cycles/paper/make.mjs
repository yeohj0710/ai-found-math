// npm install katex playwright, then: node make.mjs in.md out.pdf en|ko   (markdown subset + KaTeX -> HTML -> PDF, headless)
import {readFileSync,writeFileSync} from 'node:fs'
import {createRequire} from 'node:module'
const req=createRequire(import.meta.url); const katex=req('katex'); const KD=req.resolve('katex/dist/katex.min.css').replace(/katex\.min\.css$/,'')
const [,,inp,out,lang]=process.argv; const src=readFileSync(inp,'utf8').replace(/\r/g,'')
const css=readFileSync(KD+'katex.min.css','utf8').replace(/url\(fonts\/([^)]+?\.woff2)\)[^;}]*/g,(m,f)=>`url(data:font/woff2;base64,${readFileSync(KD+'fonts/'+f).toString('base64')}) format("woff2")`)
const esc=s=>s.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;')
const tx=(m,d)=>katex.renderToString(m,{displayMode:d,throwOnError:true,strict:false})
function inl(s){const K=[];const keep=h=>{K.push(h);return `\u0001${K.length-1}\u0002`}
 s=s.replace(/\$([^$]+)\$([,.;:)?가-힣]{0,7})/g,(_,m,p)=>keep(`<span${m.length<34?' class="nb"':''}>${tx(m,false)}${p}</span>`)).replace(/`([^`]+)`/g,(_,c)=>keep(`<code>${esc(c)}</code>`))
 s=esc(s).replace(/\[([^\]]+)\]\((https?:[^)]+)\)/g,'<a href="$2">$1</a>').replace(/\*\*([^*]+)\*\*/g,'<b>$1</b>').replace(/\*([^*]+)\*/g,'<i>$1</i>').replace(/ ?∎/g,' <span class="q">□</span>')
 for(let i=0;i<3;i++)s=s.replace(/\u0001(\d+)\u0002/g,(_,i)=>K[i]);return s}
let h='';const B=src.trim().split(/\n\n+/);let n=0
for(const b of B){n++
 if(b.startsWith('# '))h+=`<h1>${inl(b.slice(2))}</h1>`
 else if(b.startsWith('## '))h+=`<h2>${inl(b.slice(3))}</h2>`
 else if(b.startsWith('@abstract '))h+=`<div class="abs">${inl(b.slice(10))}</div>`
 else if(b.startsWith('$$'))h+=`<div class="eq">${tx(b.replace(/^\$\$|\$\$$/g,''),true)}</div>`
 else if(b.startsWith('> '))h+=`<div class="th">${inl(b.replace(/^> /gm,''))}</div>`
 else if(b.startsWith('|')){const r=b.split('\n').filter((_,i)=>i!==1).map(l=>l.slice(1,-1).split('|'));h+='<table>'+r.map((c,i)=>'<tr>'+c.map(x=>`<${i?'td':'th'}>${inl(x.trim())}</${i?'td':'th'}>`).join('')+'</tr>').join('')+'</table>'}
 else if(b.startsWith('- '))h+='<ul>'+b.split(/\n(?=- )/).map(x=>`<li>${inl(x.slice(2))}</li>`).join('')+'</ul>'
 else if(/^\d+\. /.test(b))h+='<ol>'+b.split(/\n(?=\d+\. )/).map(x=>`<li>${inl(x.replace(/^\d+\. /,''))}</li>`).join('')+'</ol>'
 else h+=`<p${n===2?' class="au"':n===3?' class="in"':/^\[\d\]/.test(b)?' class="ref"':/^\((i|ii|iii|iv|v|a|b)\) /.test(b)?' class="it"':''}>${inl(b)}</p>`}
const title=B[0].slice(2).replace(/\$([^$]+)\$/g,'$1')
const ko=lang==='ko'
const html=`<!doctype html><html lang="${lang}"><meta charset="utf-8"><title>${esc(title)}</title><style>${css}
@page{size:A4;margin:23mm 24mm 22mm}
body{font-family:${ko?'"Noto Serif KR"':'KaTeX_Main,"Cambria"'},serif;font-size:${ko?'10.6pt':'11.4pt'};line-height:${ko?1.78:1.46};color:#18222e;${ko?'word-break:keep-all;overflow-wrap:anywhere;':'hyphens:auto;'}margin:0}
h1,h2{font-family:"Noto Sans KR",sans-serif;color:#162a3e;line-height:1.3}
h1{font-size:19pt;margin:0 0 9pt;font-weight:750}h2{font-size:13.6pt;margin:19pt 0 6pt;font-weight:700;break-after:avoid}
p{margin:0 0 7.5pt;text-align:justify;orphans:2;widows:2}.au{font-family:"Noto Sans KR";font-weight:600;font-size:10.6pt;margin:0}.in{font-family:"Noto Sans KR";font-size:9.2pt;color:#4a6074;margin:0 0 13pt}
.abs{border-top:.6pt solid #bcc8d1;border-bottom:.6pt solid #bcc8d1;padding:8pt 0;margin:0 0 12pt;text-align:justify}
.th{border-left:1.6pt solid #10685f;padding:2pt 0 2pt 10pt;margin:9pt 0;text-align:justify;break-inside:avoid}.th b,p>b:first-child{color:#10685f}
.eq{margin:8pt 0;break-inside:avoid}.katex-display{margin:0}.katex{font-size:${ko?'1.09em':'1.03em'}}.nb{white-space:nowrap}
ul,ol{margin:0 0 8pt;padding-left:17pt}li{margin:0 0 4.5pt;text-align:justify}.it{padding-left:12pt;margin-bottom:4pt}
table{border-collapse:collapse;margin:8pt auto 11pt;font-size:.95em;break-inside:avoid}th{background:#d9eeea;text-align:left}td,th{padding:3.5pt 9pt}tr:nth-child(odd) td{background:#f0f5f7}
code{font-family:Consolas,monospace;font-size:.92em}a{color:#10685f;text-decoration:none}.ref{font-size:.94em;margin-bottom:4pt;text-align:left}.q{font-family:"Cambria Math"}${ko?'p,li,.abs,.th{text-align:left!important}':''}</style><body>${h}</body></html>`
writeFileSync(out.replace(/\.pdf$/,'.html'),html)
const {chromium}=await import('playwright')
const b=await chromium.launch()
const p=await b.newPage();await p.setContent(html);await p.evaluate(()=>document.fonts.ready)
const wide=await p.evaluate(()=>[...document.querySelectorAll('.eq .katex-html')].map(e=>Math.round(e.getBoundingClientRect().width)))
await p.pdf({path:out,preferCSSPageSize:true,printBackground:true,displayHeaderFooter:true,headerTemplate:'<span></span>',footerTemplate:'<div style="width:100%;text-align:center;font-size:8px;color:#4a6074;font-family:sans-serif"><span class="pageNumber"></span></div>',tagged:true,outline:true})
await b.close();console.log('eq widths',wide.join(' '))
