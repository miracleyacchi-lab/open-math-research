from pathlib import Path
import html
r=Path('renderfinal')
d=Path('volumes');d.mkdir(exist_ok=True)
files=sorted(r.glob('[0-9][0-9][0-9].html'))
for j in range(0,len(files),8):
 articles=[]
 for f in files[j:j+8]:
  s=f.read_text().split('<body>',1)[1].rsplit('</body>',1)[0]
  articles.append('<article>'+s+'</article>')
 doc='<html lang="en"><meta charset="utf-8"><title>Proof appendix</title><link rel="stylesheet" href="../article.css"><style>article + article {break-before:page}</style><body>'+''.join(articles)+'</body></html>'
 (d/f'{j//8:03}.html').write_text(doc)
