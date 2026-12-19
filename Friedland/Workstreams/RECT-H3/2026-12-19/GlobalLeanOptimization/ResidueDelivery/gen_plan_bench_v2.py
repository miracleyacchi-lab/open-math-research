"""Apples-to-apples old/stride masks for the identical actual 25-owner Plan.
Generator is not trusted; both Lean outputs check raw weights and demand."""
import hashlib,pathlib,runpy,sys,re
source,oldgen,newgen,audit,out,kind=sys.argv[1:7]
raw=pathlib.Path(oldgen).read_text()
new=pathlib.Path(newgen).read_bytes()
assert hashlib.sha256(new).hexdigest()=='5404efef1a02ceba185d01b6bdebe7b6158a126d6186c540a7547be7fd2d09b0'
head=raw[:raw.index("with (OUT/'CenteredLiteralArrays.txt')")]
if kind=='Stride':
    pre=new.decode().split('cnt=Counter()',1)[0]
    head=head.replace('recs=[F[\'packet\']', "recs=[G['packet']").replace(',U[i]+shift) for i in range(a)]', ',U[i]+shift)[:4] for i in range(a)]')
    head="import sys\nsys.argv=[sys.argv[0], "+repr(source+"/Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/centered.py")+"]\nG={'__name__':'centered_alt'}\nexec("+repr(pre)+",G)\nsys.argv=[sys.argv[0],"+repr(source)+","+repr(out)+"]\n"+head
else:
    head="import sys\nsys.argv=[sys.argv[0],"+repr(source)+","+repr(out)+"]\n"+head
ns={}
exec(head,ns)
root=pathlib.Path(audit)
base=(root/'CenteredRawArithmeticBase.lean').read_text()
base=base[base.index('namespace'):].replace('perms[g.val]![i.val]!', '(perms[g.val]!)[i.val]!')
for name,data in [('literalTail',[p[2] for p in ns['recs']]),('literalMask',[p[3] for p in ns['recs']])]+[(n,ns[n]) for n in ['pa','pi','qa','qi']]:
    repl=ns['arr'](data)
    pat=rf'(def {name}[^\n]*?)(#\[.*?\])(?= : Array Nat)' if name.startswith('literal') else rf'(def {name}[^\n]*?)(#\[.*\])$'
    base,n=re.subn(pat,lambda m:m[1]+repl,base,flags=re.M)
    assert n==1,(name,n)
guard=(root/'CenteredRawGuardsAudit.lean').read_text()
guard=guard[guard.index('namespace'):]
final=(root/'regenerated'/'CenteredRawArithmeticFinal.lean').read_text()
final=final[final.index('namespace'):]
terms='namespace RectangularH3.Centered.ArithmeticAudit\n'
for j in range(25):
    terms+=f'theorem ok{j:02} : rowPass ⟨{j},by decide⟩ = true := by decide +kernel\n'
    terms+=f'theorem demand{j:02} : demand ⟨{j},by decide⟩ := by decide +kernel\n'
terms+='end RectangularH3.Centered.ArithmeticAudit\n'
bridge=(root/'CenteredPlanBridgeAudit.lean').read_text()
bridge=bridge[bridge.index('namespace'):]
s='import CenteredCyclicNumeric\nimport CenteredOverlapReceiptAudit\nimport Mathlib.Algebra.BigOperators.Fin\n'+base+'\n'+guard+'\n'+terms+'\n'+final+'\n'+bridge
# Keep local helpers distinct when both tests are imported.
s=s.replace('ArithmeticAudit','Full'+kind+'Audit').replace('exactGrid_25_77_159','exactGrid_'+kind+'_25_77_159')
(pathlib.Path(out)/f'CenteredFull{kind}Bench.lean').write_text(s)
