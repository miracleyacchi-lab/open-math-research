import SplitR2Closed173
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
open RectangularH3.SmallWide.Split169
noncomputable section

/-- The final assembly interface for receiver 2 on *shared* raw
variables. The local witness is only used to conclude the polynomial
rank is not identically deficient: readback is at any point off the real
chart guards. The third rows at that point need not be coordinate axes. -/
theorem receiver2_joint_certificate (D : R2FrozenReceiverFrame) (T : R2ThirdFrame) :
    ∃ (E0 : D0) (E14 : D14) (den : R2Poly),
      den≠0 ∧
      (∃ x : Params → ℂ, ∃ q : R2ThirdParams → ℂ,
        Function.Surjective
          (((r2JointMatrix D (r2FixedS D) (r2FixedE E0 E14) T).map (eval (Sum.elim x q))).mulVec)) ∧
      ∀ (x : Params → ℂ) (q : R2ThirdParams → ℂ),
        eval x den≠0 → eval q (r2ThirdDen T)≠0 →
        Function.Surjective
          (((r2JointMatrix D (r2FixedS D) (r2FixedE E0 E14) T).map (eval (Sum.elim x q))).mulVec) →
        Nonempty (ReceiverReady roster next address (midRaw x) (r2ThirdRaw q) 2) := by
  let b0 : Fin 13 ↪ Fin 39 := ⟨free0, by
    intro i j h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change 26+i.val=26+j.val at h'
    omega⟩
  obtain ⟨E0,hE0⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b0
  obtain ⟨E14,hE14⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  obtain ⟨den,hd,hgate⟩ := full_chart_gate (r2Frames D)
  refine ⟨E0,E14,den,hd,r2_joint_local D (r2FixedS D) (r2FixedE E0 E14) T (r2_fixed_disj D),?_⟩
  intro x q hx hq hr
  obtain ⟨hF,hP⟩ := hgate x hx
  have hs := r2_joint_span (r2Frames D) D E0 E14 (r2FixedS D) (r2FixedE E0 E14) T
    x q (r2_frames_two D) (r2_nested_fixed_projection D E0 E14 x) hr
  exact ⟨r2_ready_at_span (r2Frames D) x (r2ThirdRaw q) ((r2ThirdPolyHead T).map (eval q))
    hF hP (r2_third_split_at T q hq) E0 E14 hE0 hE14 hs⟩

/-- Same interface, now with one nonzero polynomial guard on the
joint raw point, ready for simultaneous nonvanishing across receivers. -/
theorem receiver2_single_guard (D : R2FrozenReceiverFrame) (T : R2ThirdFrame) :
    ∃ (E0 : D0) (E14 : D14) (den : MvPolynomial R2JointParams ℂ),
      den≠0 ∧
      (∃ p : R2JointParams → ℂ, Function.Surjective
        (((r2JointMatrix D (r2FixedS D) (r2FixedE E0 E14) T).map (eval p)).mulVec)) ∧
      ∀ p : R2JointParams → ℂ, eval p den≠0 →
        Function.Surjective
          (((r2JointMatrix D (r2FixedS D) (r2FixedE E0 E14) T).map (eval p)).mulVec) →
        Nonempty (ReceiverReady roster next address (midRaw (p ∘ Sum.inl)) (r2ThirdRaw (p ∘ Sum.inr)) 2) := by
  obtain ⟨E0,E14,a,ha,hl,hr⟩ := receiver2_joint_certificate D T
  let den : MvPolynomial R2JointParams ℂ :=
    rename Sum.inl a * rename Sum.inr (r2ThirdDen T)
  have hd : den≠0 := by
    apply mul_ne_zero
    · exact fun e => ha (rename_injective Sum.inl Sum.inl_injective (e.trans (map_zero _).symm))
    · exact fun e => r2_third_den_ne T (rename_injective Sum.inr Sum.inr_injective (e.trans (map_zero _).symm))
  obtain ⟨x,q,hxq⟩ := hl
  refine ⟨E0,E14,den,hd,⟨Sum.elim x q,hxq⟩,?_⟩
  intro p hp hs
  have he : Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr)=p := by
    funext t
    cases t <;> rfl
  have hp' : eval (p ∘ Sum.inl) a * eval (p ∘ Sum.inr) (r2ThirdDen T)≠0 := by
    simpa only [den,map_mul,eval_rename] using hp
  exact hr (p ∘ Sum.inl) (p ∘ Sum.inr) (left_ne_zero_of_mul hp')
    (right_ne_zero_of_mul hp') (he.symm ▸ hs)

#print axioms receiver2_single_guard
#print axioms receiver2_joint_certificate
end
end RectangularH3.SmallWide.Split171
