import argparse,hashlib,json,re
from pathlib import Path
from itertools import groupby
parser=argparse.ArgumentParser(description='Generate one Lean third-axis specialization for the fixed paired receipt.')
parser.add_argument('receipt',type=Path)
parser.add_argument('segments',type=Path)
parser.add_argument('--receiver',type=int,choices=range(15),default=5)
parser.add_argument('--wave',type=int,default=176)
args=parser.parse_args()
raw,sg=args.receipt.read_bytes(),args.segments.read_bytes()
sha=hashlib.sha256(raw).hexdigest()
assert sha=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
d=json.loads(raw)
g=args.receiver
gprev=(g-1)%15
rr=d['receivers'][g]
m=d['owner_counts']
own=[i for i,n in enumerate(m) for _ in range(n)]
q=m[g]+m[gprev]
w=118-q
k=66-m[g]
bs=list(map(int,re.search(rf'^\|\s*⟨{g},_⟩\s*=>\s*#\[([0-9,]+)\]',sg.decode(),re.M)[1].split(',')))
assert len(bs)==38
ax=[bs[j//16]//64**(j%16)%64 for j in range(593)]
out=[]
for s,x in enumerate(rr['slots']):
    runs=[]
    raw=[]
    for _,inds in groupby(enumerate(x['completion']),key=lambda p:p[1]-p[0]):
        a=[v for i,v in inds]
        runs.append((a[0],len(a),True))
        raw.extend(a)
    for t in x['tickets']:
        c=t['combination']
        n=1+len(t['pure'])+(c['dimension'] if c else 0)
        runs.append((t['eval'],n,False))
        raw += [t['eval']]*n
    assert len(raw)==k
    assert all(own[j] not in (gprev,g) for j in set(raw))
    assert set(raw)<={j for j in range(593) if ax[j]%w==s and own[j] not in (gprev,g)}
    out.append(dict(seat=s,runs=runs,raw=raw))
assert len(out)==w
prefix='''import SplitGenericThirdRuns168
import SplitFullThirdSegments163

namespace RectangularH3.SmallWide.Split@wave@
open RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168
open Matrix MvPolynomial
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split160
noncomputable section

'''
src=prefix+'def r@g@ThirdRuns : Fin @w@ → List ThirdRun\n'
src+=''.join(f"  | {i} => ["+','.join(f"⟨{a},{n},{str(f).lower()}⟩" for a,n,f in x['runs'])+"]\n" for i,x in enumerate(out))
src+='  | _ => []\n\n'
src+='def r@g@ThirdReceipt : Fin @w@ → List ℕ\n'
src+=''.join(f"  | {i} => ["+','.join(map(str,x['raw']))+"]\n" for i,x in enumerate(out))
src+='  | _ => []\n\n'
src+='''def r@g@ThirdData : ThirdSeatRuns (@g@:Fin 15) @w@ @k@ := ⟨id,r@g@ThirdRuns⟩

set_option maxHeartbeats 1000000 in
theorem r@g@_third_check (s : Fin @w@) : r@g@ThirdData.check s=true := by
  fin_cases s <;> decide +kernel

def r@g@Third (s : Fin @w@) (j : Fin @k@) : Fin 593 :=
  r@g@ThirdData.mark r@g@_third_check s j

set_option maxHeartbeats 1000000 in
theorem r@g@_third_labels_receipt (s : Fin @w@) :
    r@g@ThirdData.labels s=r@g@ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r@g@_third_mark_receipt (s : Fin @w@) (j : Fin @k@) :
    (r@g@Third s j).val=(r@g@ThirdReceipt s)[j.val]! := by
  let h : j.val<(r@g@ThirdData.labels s).length :=
    (r@g@ThirdData.length_of_check s (r@g@_third_check s)).symm ▸ j.isLt
  have he := r@g@_third_labels_receipt s
  have h' : j.val<(r@g@ThirdReceipt s).length := he ▸ h
  change (r@g@ThirdData.labels s)[j.val]'h=(r@g@ThirdReceipt s)[j.val]!
  exact (List.getElem_of_eq he h).trans (getElem!_pos (r@g@ThirdReceipt s) j.val h').symm

theorem r@g@_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin @w@) ℂ)
    (hfull : ∀ t : Exterior roster next @g@,vecMul (z t.val) G=axis (thirdAssigned @g@ t.val))
    (s : Fin @w@) (j : Fin @k@) : vecMul (z (r@g@Third s j)) G=axis s :=
  r@g@ThirdData.factor_of_full r@g@_third_check z G hfull s j

def r@g@ThirdRow (s : Fin @w@) (j : Fin @k@) (l : Fin 118) :
    MvPolynomial (RawVar 593 118) ℂ := rawPoly (r@g@Third s j) l

theorem r@g@_full_third (E : Fin @q@ ⊕ Fin @w@ ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let G := (polyHead E (markRows (segmentedHead @g@))).map (eval p)
      (pivotBlock E ((markRows (b:=118) (segmentedHead @g@)).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next @g@,
        vecMul (fun j => p (t.val,j)) G=axis (thirdAssigned @g@ t.val)) ∧
      ∀ (s : Fin @w@) (j : Fin @k@),
        vecMul (fun l => eval p (r@g@ThirdRow s j l)) G=axis s := by
  obtain ⟨p,hp,hfull⟩ := full_segmented_third @g@ E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows (segmentedHead @g@))).map (eval p)
  refine ⟨p,hp,hfull,fun s j => ?_⟩
  simp only [r@g@ThirdRow,rawPoly,eval_X]
  exact r@g@_third_of_full z G hfull s j

#print axioms r@g@_third_mark_receipt
#print axioms r@g@_third_of_full
#print axioms r@g@_full_third
end
end RectangularH3.SmallWide.Split@wave@
'''
bridge='''import SplitReceiver@g@Third@wave@
import SplitR@g@PhysicalData@wave@

namespace RectangularH3.SmallWide.Split@wave@
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

set_option maxHeartbeats 2000000 in
theorem r@g@_physical_third_list (s : Fin @w@) :
    (r@g@PhysicalRows s).map R@g@Desc.third = r@g@ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r@g@_third_eq_physical (s : Fin @w@) (j : Fin @k@) :
    r@g@Third s j = r@g@PhysicalThird s j := by
  apply Fin.ext
  rw [r@g@_third_mark_receipt]
  let h : j.val<(r@g@PhysicalRows s).length :=
    Nat.lt_of_lt_of_eq j.isLt (r@g@PhysicalChecks s).1.symm
  have hm : j.val<((r@g@PhysicalRows s).map R@g@Desc.third).length := by
    simpa only [List.length_map] using h
  have he := r@g@_physical_third_list s
  have hr : j.val<(r@g@ThirdReceipt s).length := he ▸ hm
  change (r@g@ThirdReceipt s)[j.val]! = ((r@g@PhysicalRows s)[j.val]'h).third
  exact (getElem!_pos (r@g@ThirdReceipt s) j.val hr).trans
    (((List.getElem_of_eq he hm).symm).trans (List.getElem_map _))

theorem r@g@_physical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin @w@) ℂ)
    (hfull : ∀ t : Exterior roster next @g@, vecMul (z t.val) G=axis (thirdAssigned @g@ t.val))
    (s : Fin @w@) (j : Fin @k@) : vecMul (z (r@g@PhysicalThird s j)) G=axis s := by
  rw [← r@g@_third_eq_physical]
  exact r@g@_third_of_full z G hfull s j

#print axioms r@g@_third_eq_physical
#print axioms r@g@_physical_third_of_full
end
end RectangularH3.SmallWide.Split@wave@
'''
for label,value in dict(g=g,k=k,w=w,q=q,wave=args.wave).items():
    src=src.replace(f'@{label}@',str(value))
    bridge=bridge.replace(f'@{label}@',str(value))
Path(f'SplitReceiver{g}Third{args.wave}.lean').write_text(src)
Path(f'SplitR{g}ThirdPhysical{args.wave}.lean').write_text(bridge)
Path('Receipt.json').write_text(json.dumps(dict(sha256=sha, segments_sha256=hashlib.sha256(sg).hexdigest(), seats=out),indent=2)+'\n')
print('receiver',g,'seats',w,'columns_per_seat',k,'total',w*k,'runs',sum(len(x['runs']) for x in out),'distinct_labels',len({j for x in out for j in x['raw']}))
