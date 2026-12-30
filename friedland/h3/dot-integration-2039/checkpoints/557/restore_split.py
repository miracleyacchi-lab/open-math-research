import json,pathlib,zipfile,hashlib
p=pathlib.Path(__file__).resolve().parent
m=json.loads((p/'split-manifest.json').read_text())
out=p/m['archive'];assert not out.exists()
with out.open('wb') as f:
 for q in m['parts']:
  fn=p/(f"H3_Dot_QR14And15OuterBasesSlice{q['index']:03d}_2039.zip")
  with zipfile.ZipFile(fn) as z:b=z.read(q['member'])
  assert len(b)==q['bytes'] and hashlib.sha256(b).hexdigest()==q['sha256']
  f.write(b)
assert out.stat().st_size==m['bytes'] and hashlib.sha256(out.read_bytes()).hexdigest()==m['sha256']
with zipfile.ZipFile(out) as z:assert z.testzip() is None
print(out)
