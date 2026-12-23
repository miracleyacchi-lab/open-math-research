import FourPairedSideData1716
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

/-- q=1 has no left roots. Keep the actual empty diagonal factor,
hence its polynomial matrix is exactly identity. -/
theorem paired_left_empty1716 {l v:ℕ} (u:PairedSideSlot1716 l 1 v→ℂ):
    pairedLeftFactor1716 u=1 := by
  classical
  ext i j
  simp [pairedLeftFactor1716,pairedDiag1550,pairedDiagNormalize1550,Matrix.one_apply,Matrix.diagonal_apply]

/-- q=1: the two repeated-root labels lie in W. The left factor is
identity, so one common scaling gives the original B evaluations
nonzero and gives the actual final δ adjugate rows independent. -/
theorem paired_right_data1716 {l v δ:ℕ}
    (hv:v≤l) (hδ:δ≤l) (hCap:2*δ≤v)
    (B:Matrix (Fin l) (Fin l) ℂ[X]) (hB0:B.map (evalRingHom 0)=1)
    (tB:Fin l→ℂ) (γ:ℂ) (_hγ:γ≠0)
    (hDet:B.det=C γ*(∏j,(X-C (tB j)))) :
    Nonempty (PairedSideData1716 (q:=1) hv hδ B tB) := by
  classical
  let j(s:Fin δ):Fin v:=⟨v-δ+s.val,by have:=s.isLt;omega⟩
  let k(s:Fin δ):Fin v:=⟨v-2*δ+s.val,by have:=s.isLt;omega⟩
  have hj:Function.Injective j:=by
    intro s t he
    have h:=congrArg Fin.val he
    change v-δ+s.val=v-δ+t.val at h
    exact Fin.ext (by omega)
  have hk:Function.Injective k:=by
    intro s t he
    have h:=congrArg Fin.val he
    change v-2*δ+s.val=v-2*δ+t.val at h
    exact Fin.ext (by omega)
  let J:Fin δ↪PairedSideSlot1716 l 1 v:=⟨fun s=>Sum.inr (j s),fun s t he=>hj (Sum.inr.inj he)⟩
  let K:Fin δ↪PairedSideSlot1716 l 1 v:=⟨fun s=>Sum.inr (k s),fun s t he=>hk (Sum.inr.inj he)⟩
  have hJK:∀s t,J s≠K t:=by
    intro s t he
    have h:=congrArg Fin.val (Sum.inr.inj he)
    change v-δ+s.val=v-2*δ+t.val at h
    have:=t.isLt
    omega
  obtain ⟨u0,hu0,hEq0,hOnly0⟩:=paired_side_values1716 J K hJK ({0}:Finset ℂ)
  obtain ⟨σ,hσ,hDetσ,ζ,hζ,hTail⟩:=paired_scaled_tail_actual1630 hδ B hB0
    (fun i:Fin v=>u0 (Sum.inr i)) j
  let u:PairedSideSlot1716 l 1 v→ℂ:=fun a=>u0 a*σ
  have hu:∀a,u a≠0:=fun a=>mul_ne_zero (by simpa using hu0 a) hσ
  have hEq:∀s,u (J s)=u (K s):=fun s=>congrArg (·*σ) (hEq0 s)
  have hOnly:∀a b,u a=u b→a=b∨(∃s,a=J s∧b=K s)∨(∃s,a=K s∧b=J s):=
    fun a b he=>hOnly0 a b (mul_right_cancel₀ hσ he)
  have hSep:∀a i,u a≠tB i:=by
    intro a i he
    cases a with
    | inl a=>exact Fin.elim0 a.2
    | inr a=>
      have hz:(B.map (evalRingHom (u (Sum.inr a)))).det=0:=by
        change ((evalRingHom (u (Sum.inr a))).mapMatrix B).det=0
        rw [←RingHom.map_det,hDet,map_mul,map_prod]
        have hzero:evalRingHom (u (Sum.inr a)) (X-C (tB i))=0:=by simp [he]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero,mul_zero]
      exact hDetσ a hz
  refine ⟨⟨J,K,u,hJK,hu,hEq,hOnly,hSep,?_,?_,?_,?_⟩⟩
  · intro _ i
    exact Fin.elim0 i
  · intro i a b _
    have ha:=a.isLt
    have hb:=b.isLt
    exact Fin.ext (by split_ifs at ha hb <;> omega)
  · intro a
    exact Fin.elim0 a.2
  · have hL:pairedLeftFactor1716 u=1:=paired_left_empty1716 u
    have hCoord(s:Fin δ):pairedTailIndex1550 hv (j s)=pairedTailIndex1550 hδ s:=by
      apply Fin.ext
      change l-v+(v-δ+s.val)=l-δ+s.val
      omega
    convert hTail using 2
    ext i a
    change (((pairedLeftFactor1716 u*B).map (evalRingHom (u (Sum.inr (j i))))).adjugate)
      (pairedTailIndex1550 hv (j i)) (pairedTailIndex1550 hδ a)=ζ i (pairedTailIndex1550 hδ a)
    rw [hL,one_mul,hCoord,hζ]

#print axioms paired_left_empty1716
#print axioms paired_right_data1716
end
end RectangularH3.Four.V24
