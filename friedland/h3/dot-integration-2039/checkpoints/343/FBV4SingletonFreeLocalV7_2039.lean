import FBV4LocalOriginalTemplateV5_2039
import Mathlib.Logic.Equiv.Fin.Basic

/- Original pair6, d=0: actual free source coordinates are a single real
   coordinate basis, so use their explicit coordinate bijection instead
   of asking typeclass search to see a definitionally square matrix. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

theorem v4_local_pair6_free:V4LocalWitness 6 := by
  classical
  let D:V4LocalFactors 6:={
    X:=fun o a=>if a.val=o.val+6 then 1 else 0
    Y:=fun _ _=>1
    RX:=fun _ _=>0
    RY:=fun _ _=>1
    sameX:=by
      intro l l' e h
      have h0:(false:Bool)=true:=h
      cases h0
    sameY:=by
      intro l l' b b' e f h
      have h0:(false:Bool)=true:=h
      cases h0 }
  let row:LU 6≃LOsrc 6:=Fin.castIso (by decide +kernel)
  have aRead (o:LOsrc 6) (i:LU 6):v4localA 6 D o i=if o=row i then 1 else 0:=by
    change (if (v4localFreeA 6 i).val=o.val+6 then (1:ℂ) else 0)*1=_
    have hv:(v4localFreeA 6 i).val=6+i.val:=by
      change 6+i.val/1=6+i.val
      rw [Nat.div_one]
    rw [hv]
    have eq:6+i.val=o.val+6 ↔ o=row i :=by
      constructor
      · intro h
        apply Fin.ext
        change o.val=i.val
        omega
      · intro h
        have z:=congrArg Fin.val h
        change o.val=i.val at z
        omega
    rw [if_congr eq (fun _=>rfl) (fun _=>rfl),mul_one]
  unfold V4LocalWitness
  refine ⟨D,?_⟩
  apply augmentMatrix_surjective
  intro T
  refine ⟨fun i j=>T (row i) j,0,fun _=>0,?_⟩
  simp only [Matrix.zero_mul,add_zero,zero_smul,Finset.sum_const_zero]
  ext o j
  simp only [Matrix.mul_apply,aRead]
  rw [Finset.sum_eq_single (row.symm o)]
  · simp
  · intro i _ hn
    have ne:o≠row i:=by
      intro eq
      apply hn
      apply row.injective
      rw [row.apply_symm_apply]
      exact eq.symm
    simp [ne]
  · simp

#print axioms v4_local_pair6_free
end
end RectangularH3.FBOriginalV24
