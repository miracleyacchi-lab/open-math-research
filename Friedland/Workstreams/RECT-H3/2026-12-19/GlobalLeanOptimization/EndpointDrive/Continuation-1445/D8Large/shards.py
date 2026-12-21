from pathlib import Path
d=Path(__file__).resolve().parent
s=(d/'D8LargeRelationDonorEight1445.lean').read_text()
start=s.index('private def weightsR')
end=s.index('theorem large_relation_first_inverse_donor_columns1445')
s=s[start:end]
a=s.index('/-- Check eight lanes')
b=s.index('private theorem hR',a)
s=s[:a]+'''def Check (t : I8) : Prop :=
    (∑ e : Fin 57, weightsR t e * wr t e) =
      pack betaR1422 (List.ofFn (rr t)) + 1009*pack betaR1422 (List.ofFn (qr t))
'''+s[b:]
s+='''
theorem checked_entry (t : I8) (k : Fin 8) (h : Check t) :
    (∑ r : Fin 8 × Fin 57, (paddedLargeU1445 r.1 r.2 : ZMod 1009) *
      galeReduced1422 L8 sharedH1422 r (t,k)) =
        (if (finSumFinEquiv t).val=0 ∧ k=0 then 1 else 0) := by
  change (∑ r : Fin 8 × Fin 57, (paddedLargeU1445 r.1 r.2 : ZMod 1009) *
    ((L8 r.1 t : ZMod 1009) * (hr t r.2 k : ZMod 1009))) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa only [cast_weightsR, rr, Finset.sum_mul, mul_assoc, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] using hR t k h

#print axioms checked_entry
'''
(d/'D8LargeRelationRetainedCore1445.lean').write_text('''import D8LargeRelationDonorEight1445
namespace RectangularH3.Case3aD8Gale.Retained1445
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
'''+s+'end RectangularH3.Case3aD8Gale.Retained1445\n')
mods=[]
for lo in range(1,49,8):
 m=f'D8LargeRelationRetained{lo:02}To{lo+7:02}1445';mods.append(m)
 (d/(m+'.lean')).write_text(f'''import D8LargeRelationRetainedCore1445
namespace RectangularH3.Case3aD8Gale.Retained1445
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem check{lo:02} : ∀ i : Fin 8, Check (.inr (Fin.ofNat 49 ({lo}+i.val))) := by
  unfold Check
  decide +kernel

#print axioms check{lo:02}
end RectangularH3.Case3aD8Gale.Retained1445
''')
s='\n'.join('import '+m for m in mods)+'''
namespace RectangularH3.Case3aD8Gale
open Gale Matrix
open scoped BigOperators

theorem large_relation_first_inverse_row1445 (t : I8) (k : Fin 8) :
    (∑ r : Fin 8 × Fin 57, (paddedLargeU1445 r.1 r.2 : ZMod 1009) *
      galeReduced1422 L8 sharedH1422 r (t,k)) =
        (if (finSumFinEquiv t).val=0 ∧ k=0 then 1 else 0) := by
  cases t with
  | inl ti => exact large_relation_first_inverse_donor_columns1445 ti k
  | inr ti =>
    by_cases hz : ti = 0
    · subst ti
      exact large_relation_first_inverse_first_retained1445 k
    apply Retained1445.checked_entry
    have hpos : 0 < ti.val := by
      by_contra! h
      exact hz (Fin.ext (by omega))
    have useRange (lo : Nat) (h : ∀ i : Fin 8, Retained1445.Check (.inr (Fin.ofNat 49 (lo+i.val))))
        (ha : lo ≤ ti.val) (hb : ti.val < lo+8) : Retained1445.Check (.inr ti) := by
      let i : Fin 8 := ⟨ti.val-lo,by omega⟩
      have he : Fin.ofNat 49 (lo+i.val) = ti := by
        apply Fin.ext
        change (lo+(ti.val-lo))%49=ti.val
        rw [Nat.add_sub_of_le ha,Nat.mod_eq_of_lt ti.isLt]
      simpa only [he] using h i
'''
for lo in range(1,41,8):
 s+=f'    by_cases h{lo} : ti.val < {lo+8}\n    · exact useRange {lo} Retained1445.check{lo:02} (by omega) h{lo}\n'
s+='    exact useRange 41 Retained1445.check41 (by omega) ti.isLt\n\n#print axioms large_relation_first_inverse_row1445\nend RectangularH3.Case3aD8Gale\n'
(d/'D8LargeRelationFirstInverseRow1445.lean').write_text(s)
(d/'SHARD-ORDER').write_text('\n'.join(['D8LargeRelationRetainedCore1445',*mods,'D8LargeRelationFirstInverseRow1445'])+'\n')
