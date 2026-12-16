import pathlib,re,json,pymupdf,unicodedata,hashlib,io,zipfile
r=pathlib.Path('volumes')
main=pathlib.Path('renderall/main.pdf')
docs=sorted(r.glob('[0-9][0-9][0-9].pdf'))
assert len(docs)==16,len(docs)
final=pathlib.Path('Friedland-Rectangular-H3-Proof-Standalone.pdf')
pages=pymupdf.open()
with pymupdf.open(main) as p:
 pages.insert_pdf(p)
 table=[[1,'Part I: Statement and proof outline',1]]
 table.extend([level+1,title,n] for level,title,n in p.get_toc() if n>0)
offset=pages.page_count
links={}
table.append([1,'Part II: Detailed component proofs and finite verification',offset+1])
unmapped=[]
norm=lambda s: ''.join(unicodedata.normalize('NFKC',s).split())
for d in docs:
 hd=json.loads(d.with_suffix('.headings').read_text())
 with pymupdf.open(d) as p:
  pages.insert_pdf(p)
  bookmarks=iter([(level,title,page) for level,title,page in hd['toc'] if level<=2])
  for ref,name in hd['marks']:
   target_level=(2 if ref.startswith('src') else 1)
   for level,title,page in bookmarks:
    if level==target_level and norm(title)==norm(name):
     links[ref]=offset+page-1
     table.append([1+level,name,offset+page])
     break
   else:
    unmapped.append((d.name,ref,name))
  offset+=p.page_count

new_links=0
missing=[]
for page in pages:
 for lk in page.get_links():
  url=lk.get('uri','')
  if not url.startswith('https://h3.internal.invalid/'):continue
  dest=url.split('/')[-1]
  if dest not in links:
   missing.append((page.number+1,dest))
   continue
  page.update_link({'kind':pymupdf.LINK_GOTO,'xref':lk['xref'],'from':lk['from'],'page':links[dest],'to':pymupdf.Point(0,0),'zoom':0})
  new_links+=1
 # Keep the original main-text page numbers; the appendix gets PDF-wide folios.
 if page.number>=6:
  page.insert_text((page.rect.width-75,page.rect.height-25),str(page.number+1),fontsize=8,fontname='helv',color=(.26,.36,.41))
print('unmapped rendered headings:',unmapped[:25],len(unmapped))
print('unresolved internal targets:',missing[:25],len(missing))
assert not missing and not unmapped
pages.set_toc(table,collapse=2)
replay=pathlib.Path('renderall/RECT-H3-replay.zip').read_bytes()
pages.embfile_add('RECT-H3-replay.zip',replay,filename='RECT-H3-replay.zip',desc='Exact sources, code and data for offline replay')
pages.set_metadata({'title':'Generic Rank of Rectangular Three-Tensors: the H3 Range','subject':'Standalone paper with component proofs and reproducibility archive','keywords':'Friedland, rectangular H3, tensor rank, tangent spaces'})
pages.save(final,garbage=4,deflate=True,deflate_fonts=True)
pages.close()
with pymupdf.open(final) as p:
 assert p.page_count==offset and p.embfile_get('RECT-H3-replay.zip')==replay
 assert sum(l['kind']==pymupdf.LINK_GOTO for pg in p for l in pg.get_links())>=new_links
 z=zipfile.ZipFile(io.BytesIO(replay))
 assert z.testzip() is None
 for line in z.read('SHA256SUMS').decode().splitlines():
  checksum,f=line.split('  ',1)
  assert hashlib.sha256(z.read(f)).hexdigest()==checksum
 print(f'{p.page_count} pages; {len(p.get_toc())} bookmarks; {new_links} resolved PDF cross-links; {len(z.namelist())} ZIP members; {final.stat().st_size} bytes')
 want=[0,1,2,3,4,5,6,links['ap002'],links['ap007'],links['ap010'],links['ap016'],links['four-endpoint']]
 want.extend(range(10,p.page_count,61))
 out=pathlib.Path('qa_short');out.mkdir(exist_ok=True)
 for i in sorted(set(want)):
  p[i].get_pixmap(matrix=pymupdf.Matrix(.68,.68)).save(out/f'{i+1:04}.png')
 blanks=[i+1 for i,page in enumerate(p) if len(page.get_text().strip())<=4]
 print('Empty or nearly empty pages:',blanks)
