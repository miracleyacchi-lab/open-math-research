from pathlib import Path
import re,sys
s=Path(__file__).resolve().parent.parent
src=s.parent.parent/'h3-publish-1703/BAND'
r,*cuts=map(int,sys.argv[1:]); u=r+2; n=f'BandRows{r}To{u}1703'
a=(src/(n+'.lean')).read_text()
splits=set(cuts)
ranges=[(p,q,l in splits) for l in (0,6) for p,q in ([(l,l+3),(l+3,l+6)] if l in splits else [(l,l+6)])]
head=a[a.index('namespace'):a.index('private theorem')]
imports=['import BandCanonicalU1624']; hs=[]; bs=[]
for idx,(p,q,split) in enumerate(ranges):
 v=2258 if split else 1703
 imports.append(f'import BandFolded{r}To{u}Mark{p}To{q}{v}Entry')
 nn=('S' if split else 'N')+f'{r}T{p}'
 hs.append(f'''private theorem sameLeft{idx} : ∀ (r : Fin 2) (j : Dt × Qt),
    canonU1624 (liftRow r) j = {nn}.leftRow r j := by
  decide +kernel
''')
 final=idx+1==len(ranges)
 branch=[f'  by_cases hb{idx} : t.val < {q}'] if not final else []
 lead=('  · ' if not final else '  ') 
 cont=('    ' if not final else '  ')
 branch.append(lead+f'let b : Fin {q-p} := ⟨t.val-{p},by omega⟩')
 branch += [cont+x for x in [f'have he : (⟨{p}+b.val,by omega⟩ : Ot) = t := by',
 f'  apply Fin.ext; change {p}+(t.val-{p})=t.val; omega',
 f'have h := band_inverse_row{r}_marks{p}to{q}_{v} r b k','dsimp only at h',
 'have hp := Eq.mp (congrArg (fun tt : Ot =>',
 f'  (∑ j : Dt × Qt, ({nn}.leftRow r j : ZMod 1009) * donorReduced1522 L H pi eta j (tt,k)) =',
 f'    (if 10*tt.val+k.val = {r}+r.val then 1 else 0)) he) h',
 f'simp only [sameLeft{idx}]','exact hp']]
 bs.extend(branch)
tail=f'theorem all_rows (r : Fin 2) : rowChecked1624 (liftRow r) := by\n  intro t k\n' + '\n'.join(bs)+'\n\n'+a[a.index('#print axioms'):]
(s/(n+'.lean')).write_text('\n'.join(imports)+'\n\n'+head+'\n'.join(hs)+'\n'+tail)
