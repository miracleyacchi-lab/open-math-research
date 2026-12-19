from pathlib import Path
import re
here=Path(__file__).resolve().parent
for p in here.glob('B*Table[0-9][0-9].lean'):
 s=p.read_text()
 s=re.sub(r'^private theorem [wz]fOK.*\n','',s,flags=re.M)
 s=s.replace('directReceiptCheck (wc g) (zc g)','directReceiptCheck wf zf')
 s=re.sub(r'^private theorem cacheDemand.*\n','',s,flags=re.M)
 s=s.replace('paddedCount_of_cachedDirect _ _ _ _ _ _ _ _ wfOK zfOK cacheCap','paddedCount_of_directReceiptCheck _ _ _ _ _ _ cacheCap')
 a=s.index('theorem demandOK'); b=s.index('#print',a)
 s=s[:a]+'''private def demandFast : Prop :=
  slots g * cap g - (''' + re.search(r'def demandCached.*?\((\d+)-size g', (here/s.splitlines()[0].split()[1]).with_suffix('.lean').read_text(),re.S)[1]+'''-size g-size (gpre g)) ≤
    (List.ofFn (fun v => wf v - 1)).sum + (List.ofFn (fun v => zf v - 1)).sum
instance : Decidable demandFast := by unfold demandFast; infer_instance
private theorem demandFastOK : demandFast := by decide +kernel
theorem demandOK : demand g := by
  unfold demand
  rw [wf_eq, zf_eq]
  exact demandFastOK

'''+s[b:]
 (here/p.name.replace('Table','Compact')).write_text(s)
