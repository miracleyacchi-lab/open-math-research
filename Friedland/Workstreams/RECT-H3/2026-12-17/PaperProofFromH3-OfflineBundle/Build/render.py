import json, re, subprocess, io, zipfile, posixpath, html, os, sys
from collections import defaultdict
from hashlib import sha256
from pathlib import Path, PurePosixPath as PP
from concurrent.futures import ThreadPoolExecutor
from lxml import html as lh
d=Path(__file__).parent
g=json.loads((d/'graph-final.json').read_text()); base=g['base']; ref=g['ref']
E={(e['pin'],e['path']):e['oid'] for e in g['entries']}
aliases={(c,p):(a,b) for c,p,a,b in g['aliases']}
def canonical(k):return aliases.get(k,k)
def raw(k):return (d/'objects'/E[k]).read_bytes()
def src(k):return raw(k).decode('utf-8','replace')
def esc(x):return html.escape(x,quote=True)
edges=defaultdict(dict)
for c,p,link,a,b in g['edges']:edges[c,p][link]=canonical((a,b))
docs=list(dict.fromkeys(canonical(k) for k in E if k[1].endswith('.md')))
core=[canonical(tuple(k)) for k in g['core']]
deletes={'SHA256SUMS','PROOF_TRACE.md','LEDGER.md','AGENTS.md'}
docs=[k for k in docs if PP(k[1]).name not in deletes]
# Keep all distinct document content, but present later audits first as the canonical route.
docs=list(dict.fromkeys(core+[k for k in docs if '/PaperProofFromH3' in k[1] and k not in core]+sorted(k for k in docs if '/PaperProofFromH3' not in k[1])))
arts={k:('part-'+str(i+1) if i<len(core) else 'app-'+str(i-len(core)+1)) for i,k in enumerate(docs)}
links=defaultdict(list)
for k in E: links[k[1]].append(canonical(k))
assets={k:'evidence/'+k[0][:12]+'/'+k[1] for k in E if not k[1].endswith('.md')}
def render(k):
 s=src(k)
 if k[1].endswith('/FIRST_1000.md'):
  def table(m):
   a=re.sub(r'\\hline','',m[1])
   rows=[[y.strip() for y in x.strip().split('&')] for x in re.split(r'\\\\',a) if x.strip()]
   assert rows and all(len(r)==len(rows[0]) for r in rows)
   return '\n\n'+ '\n'.join(['| '+ ' | '.join('$'+x+'$' for x in rows[0])+' |', '| '+' | '.join('---' for x in rows[0])+' |']+['| '+ ' | '.join('$'+x+'$' for x in r)+' |' for r in rows[1:]])+'\n\n表 ('+m[2]+')\n\n'
  s=re.sub(r'(?:\$\$|\\\[)\s*\\begin\{array\}\{[^}]+\}(.*?)\\end\{array\}\s*\\tag\{([^}]+)\}\s*(?:\$\$|\\\])',table,s,flags=re.S)
 # Normalize standard GitHub/TeX equation delimiters without touching fenced blocks.
 fence=False;ls=[]
 for line in s.splitlines():
  if line.startswith(('```','~~~')):
   if not fence and ls and ls[-1].strip():ls.append('')
   fence=not fence
  if not fence:
   line=re.sub(r'\{\\rm\s+([^{}]+)\}',lambda m:r'\mathrm{'+m[1]+'}',line)
   line=re.sub(r'\{\\bf\s*([^{}]+)\}',lambda m:r'\mathbf{'+m[1]+'}',line)
   line=re.sub(r'\{([^{}]+)\\over\s*([^{}]+)\}',lambda m:r'\frac{'+m[1].strip()+'}{'+m[2].strip()+'}',line)
   line=line.replace(r'\hbox{',r'\text{').replace(r'\tbinom',r'\binom')

  # A first '[' on an array row is mathematical, not TeX's optional line-space argument.
  if not fence and line.lstrip().startswith('[') and '&' in line and r'\\' in line:
   line='  {}'+line.lstrip()
  ls.append(line)
 p=subprocess.run(['pandoc','--from=markdown+tex_math_single_backslash+tex_math_dollars','--to=html5','--mathml','--wrap=none'],input=('\n'.join(ls)+'\n').encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 if p.returncode:
  return k,'<pre>'+esc(s)+'</pre>','pandoc failed: '+p.stderr.decode(errors='replace'),[]
 soup=lh.fragment_fromstring(p.stdout.decode(),create_parent="div")
 art=arts[k]; hs={}
 for tag in soup.xpath(".//*[@id]"):
  previous=tag.get("id");hs[previous]=art+"--"+previous;tag.set("id",hs[previous])
 for tag in soup.xpath(".//h1"):tag.tag="h2"
 for tag in soup.xpath(".//script|.//iframe|.//object|.//embed|.//audio|.//video|.//img"):
  if tag.tag=="img":
   repl=lh.Element("span"); repl.text="図の出典: "+tag.get("alt","")+" "+tag.get("src","");repl.tail=tag.tail;tag.getparent().replace(tag,repl)
  else: tag.drop_tree()
 external=[]
 for a in soup.xpath(".//a[@href]"):
  href=a.get('href'); t=edges[k].get(href)
  if href.startswith('#'):
   a.set('href','#'+hs.get(href[1:],art))
   continue
  if t not in arts and not t:
   stem=href.split('#',1)[0]
   if stem.startswith(('https://','http://')):
    m=re.search(r'github\.com/miracleyacchi-lab/open-math-research/(?:blob|tree)/([a-f0-9]+)/(.+)',stem)
    if m:
     pin,path=m.groups()
     choices=list(dict.fromkeys(links.get(path,[])))
     if choices:t=next((v for v in choices if v[0].startswith(pin)),choices[0])
   else:
    loc=posixpath.normpath(posixpath.join(posixpath.dirname(k[1]),stem))
    choices=list(dict.fromkeys(links.get(loc,[])))
    if choices:t=next((v for v in choices if v[0]==k[0]),choices[0])
  if href.endswith('/Fortyeight/frozen'):
   a.set('href','#verification')
   a.set('title','固定ソースの展開方法とハッシュは同梱資料の説明を参照')
   continue
  if not t and href.startswith(('../','./')):
   folder=posixpath.normpath(posixpath.join(posixpath.dirname(k[1]),href.split('#')[0])).rstrip('/')
   candidates=[q for q in docs if q[1].startswith(folder+'/')]
   if candidates:
    t=next((q for q in candidates if PP(q[1]).name in ('PROOF.md','README.md','LOWER34.md')),candidates[0])
  if 'open-math-research/commit/' in href or re.search(r'/LEDGER\.md(?:#.*)?$',href):
   a.set('href','#verification')
   a.set('title','来歴参照: '+href)
   continue
  if t in arts: a.set('href','#'+arts[t])
  elif t in assets or (t and t in E):
   a.set('href','#verification')
   a.set('title','同梱する原典・検証ファイル: '+PP(t[1]).name)
  elif 'open-math-research' in href or not href.startswith(('https://','http://','mailto:')):
   external.append((href,' '.join(a.text_content().split())))
   a.set('href','#unresolved')
   a.set('title','未内部化: '+href)
  else:
   # Bibliographic citations are optional links; no external asset is loaded.
   a.set('rel','noreferrer')
 return k,lh.tostring(soup,encoding='unicode'),p.stderr.decode(errors='replace'),external
with ThreadPoolExecutor(6) as pool:
 outputs=dict((k,(body,warn,external)) for k,body,warn,external in pool.map(render,docs))
css="""@page{size:A4;margin:19mm 17mm 19mm}*{box-sizing:border-box}html{scroll-behavior:auto}body{font-family:"Noto Serif CJK JP",serif;color:#18232e;line-height:1.56;margin:2em auto;max-width:78em;padding:0 1.6em}h1,h2,h3,h4{font-family:"Noto Sans CJK JP",sans-serif;color:#203f5b;line-height:1.28;break-after:avoid}h1{font-size:2rem}h2{font-size:1.4rem}h3{font-size:1.14rem}p,li{orphans:2;widows:2}a{color:#165276;text-decoration:underline;text-underline-offset:.15em}article{border-top:1px solid #b9c7d1;padding-top:1em;margin-top:2em;scroll-margin-top:1em}article p.note{font-family:sans-serif;color:#425465;font-size:.83em;overflow-wrap:anywhere}table{border-collapse:collapse;width:100%;margin:.8em 0;font-size:.92em}th,td{border:1px solid #cad5df;padding:.32em .48em;text-align:left;vertical-align:top;overflow-wrap:anywhere}th{background:#edf3f6}thead{display:table-header-group}tr{break-inside:avoid}pre{background:#f4f6f7;white-space:pre-wrap;overflow-wrap:anywhere;font-size:.85em;padding:.6em}code{font-family:"DejaVu Sans Mono",monospace;font-size:.92em;overflow-wrap:anywhere}blockquote{border-left:3px solid #b2c1cb;padding-left:.7em;margin-left:.3em}math[display=block]{font-size:1.01em;max-width:100%;overflow-wrap:anywhere}nav ol{padding-inline-start:2em}.alert{border-left:5px solid #8c5d22;background:#faf5ea;padding:1em 1.1em}.contents{columns:2;gap:2em}.compact{font:0.84rem "Noto Sans CJK JP",sans-serif}.back{font-size:.78em}@media(max-width:600px){.contents{columns:1}body{margin:1em auto;padding:0 .9em}}@media print{body{font-size:9.5pt;margin:0;padding:0;max-width:none}a{color:#234660;text-decoration:none}.back{display:none}article{border-top:0;break-before:page;margin:0;padding:0}.contents{columns:2}math{font-size:.96em}}"""
def label(k):
 title=re.search(r'^#\s+(.+)$',src(k),re.M)
 return title.group(1) if title else PP(k[1]).stem
groups=[
 '公式命題と共通の接写像','短第三軸、対角、初期ギャップ','第一軸4〜12',
 '低欠損 SECOND・THIRD','第一軸13〜24','第一軸25〜47','第一軸48以上','証明の範囲と検証状態'
]
heading='<h1>Friedland 予想・長方形 H3</h1><p>紙面証明と証明付録｜参照を文書内でたどれるオフライン版</p>'
cover='<div class="alert"><strong>統合の範囲。</strong> 公式の厳密範囲の13分岐、共通の整数格子への帰着、及び採録した局所論証を一冊に収録した。付録中の古い導入・対象範囲は各固定版のもので、本文が指定する条件と訂正を優先する。本文や付録の採録は独立再証明やLean・公式検証を意味しない。未収録・未同定の参照は末尾「参照の照合」に区別した。</div>'
nav='<nav id="contents"><h2>本文の目次</h2><ol>'+''.join(f'<li><a href="#{arts[k]}">{esc(title)}</a></li>' for k,title in zip(core,groups))+'</ol><p><a href="#appendix">証明付録の索引</a>　｜　<a href="#verification">有限検証と原典</a>　｜　<a href="#unresolved">参照の照合</a></p></nav>'
ap='<nav id="appendix"><h2>証明付録の索引</h2><ol class="contents compact">'+''.join(f'<li><a href="#{arts[k]}">{esc(label(k))}</a></li>' for k in docs[len(core):])+'</ol></nav>'
sections=[]
for k in docs:
 c,p=k;art=arts[k];idx=docs.index(k)
 name=groups[idx] if idx<len(core) else '付録 '+str(idx-len(core)+1)+'｜'+label(k)
 body=outputs[k][0]
 sections.append(f'<article id="{art}"><a class="back" href="#contents">目次へ戻る</a><h1>{esc(name)}</h1><p class="note">{esc(p.removeprefix(base+"/"))} · {c[:12]}</p>{body}</article>')
limited=[]
for k,(_,_,extra) in outputs.items():
 for href,title in extra:
  limited.append((arts[k],href,title))
unique=sorted(set(limited))
miss='<article id="unresolved"><h1>参照の照合</h1><p>下は文書内の章に一意に割り当てられなかった参照。来歴・台帳と証明に不可欠な参照とは区別する。これは未証明箇所の個数ではない。</p><ul>'
miss+=''.join(f'<li><a href="#{a}">{a}</a>: {esc(t)} <code>{esc(h)}</code></li>' for a,h,t in unique)
miss+='</ul></article>'
ver='<article id="verification"><h1>有限検証と原典</h1><p>同梱の再現用資料には、採録元の改変前テキスト、有限体または厳密有理数の検証コード、結果ログ、原典のSHA256を収める。全階数検証、補助微分の階数検証、整数条件の選別は別々に扱う。既に固定ログの照合に留めた箇所を改めて実行済みとはしない。</p><p>枝から再現用資料に進む場合は、元のディレクトリと対象コミットをマニフェストで特定する。スクリプトは実行内容を確認してから動かす。</p></article>'
doc='<!DOCTYPE html><html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>長方形 H3 統合証明・オフライン稿</title><style>'+css+'</style></head><body>'+heading+cover+nav+''.join(sections[:len(core)])+ap+''.join(sections[len(core):])+ver+miss+'</body></html>'
book=d/'Rectangular-H3-offline.html';book.write_text(doc)
stats={'chapters':len(core)-1,'appendices':len(docs)-len(core),'assets':len(set(E.values())),'unresolved_hrefs':len(unique),'missing_git_blobs':len(g['missing']),'pandoc_math_warning_sources':sum(bool(z[1]) for z in outputs.values()),'mathml_equations':doc.count('<math ')}
(d/'STATUS.json').write_text(json.dumps(stats,ensure_ascii=False,indent=2)+'\n')
(d/'unresolved.tsv').write_text(''.join('\t'.join(z)+'\n' for z in unique))
(d/'render-warnings.txt').write_text(''.join(k[1]+':\n'+z[1] for k,z in outputs.items() if z[1]))
manifest=[]
zipfile_path=d/'Rectangular-H3-replay.zip'
with zipfile.ZipFile(zipfile_path,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
 z.write(book,book.name)
 for k in list(dict.fromkeys(canonical(k) for k in E)):
  b=raw(k)
  n='evidence/'+k[0][:12]+'/'+k[1]
  manifest.append(f'{sha256(b).hexdigest()}  {n}')
  z.writestr(n,b)
 z.writestr('SHA256SUMS','\n'.join(manifest)+'\n')
 z.writestr('STATUS.json',(d/'STATUS.json').read_bytes())
 z.writestr('unresolved.tsv',(d/'unresolved.tsv').read_bytes())
 z.writestr('SOURCE_INDEX.tsv','pin\tpath\tarchive_path\n'+''.join(c+'\t'+p+'\t'+'evidence/'+canonical((c,p))[0][:12]+'/'+p+'\n' for c,p in E))
 z.write(d/'verify_bundle.py','verify_bundle.py')
 z.write(d/'REPLAY.ja.md','REPLAY.ja.md')
print(json.dumps(stats,ensure_ascii=False));print('html and zip bytes',book.stat().st_size,zipfile_path.stat().st_size)
