import pathlib,re,subprocess,concurrent.futures
r=pathlib.Path('renderfinal')
text=(r/'appendix.md').read_text()
head=re.compile(r'(?m)^# [^\n]* \{#(?:reading-map|four-endpoint|ap\d{3})\}')
markers=list(head.finditer(text))
assert len(markers)==127,len(markers)
parts=[text[a.start():b.start()] for a,b in zip(markers,markers[1:])]+[text[markers[-1].start():]]
def convert(i):
 m=parts[i]
 # Persistent named links will be converted to PDF internal destinations during assembly.
 m=re.sub(r'\]\(#((?:src|ap)\d+)\)',r'](https://h3.internal.invalid/\1)',m)
 # Retain literal symbol-heavy text in logs. Convert customary Unicode formula delimiters in prose via Pandoc only.
 res=subprocess.run(['pandoc','-f','markdown+tex_math_single_backslash-raw_tex','-t','html5','--mathml','--lua-filter=math.lua','--no-highlight','--wrap=none'],input=m,text=True,capture_output=True,check=True)
 (r/f'{i:03}.warn').write_text(res.stderr)
 header='<!doctype html><html lang="en"><meta charset="utf-8"><title>Rectangular H3: proof appendix</title><link rel="stylesheet" href="../article.css"><body>'
 (r/f'{i:03}.html').write_text(header+res.stdout+'</body></html>')
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as p:list(p.map(convert,range(len(parts))))
print('wrote',len(parts),'HTML packets')
