from pathlib import Path
import sys,json,re,hashlib
p=Path(__file__).resolve().parent
code=(p/'Walk.lean').read_text().split('\n',1)[1]
for k in sys.argv[1:]:
 f=Path(json.loads((p/'files.json').read_text())[k]['path'])
 s=f.read_text()
 i=s.index('def oneColumn ')
 j=s.index('set_option',i)
 n,r=re.search(r'def columnOK \(z:Fin (\d+)\).*? t\) (\d+) = true',s[i:j]).groups()
 t=code+f'''
def columnOK (z:Fin {n}) : Prop := ∀ t:Fin 1,
  Across.run z.val (idx z).2.val (crCode ((idx z).1,dU (idx z).1 (idx z).2)).val {r}
    (W{k}.R t).toList (blocky t (idx z).1).toList (dS t).toList = true
'''
 s=s[:i]+t+s[j:]
 i=s.index('  have e := _root_.Friedland.Word.Numeric.at_index (oneColumn')
 j=s.index('  exact eq_of_beq e',i)+len('  exact eq_of_beq e')
 s=s[:i]+f'''  exact Across.array_walk z.val (idx z).2.val (crCode ((idx z).1,dU (idx z).1 (idx z).2)).val {r}
    (W{k}.R t) (blocky t (idx z).1) (dS t) (h z t) i'''+s[j:]
 f.write_text(s)
 print(k,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
