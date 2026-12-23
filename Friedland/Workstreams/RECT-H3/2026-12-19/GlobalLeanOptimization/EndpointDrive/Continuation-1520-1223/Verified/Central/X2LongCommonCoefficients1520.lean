import X2LongAlignedColumns1520
import X2LongAffineCommon1520
import X2LongStripeGuard1520

namespace RectangularH3.X2
open scoped BigOperators
open Matrix Module Submodule

/-- Aligned long original (75),(77) coefficient system on a single
literal donor, not a separate specialization for each condition.
The actual anchor s₁ is the star slope when present; the next anchor
s₀ is chosen off the complete slope list and s₁. -/
theorem x2_long_aligned_common_coefficients1520
    {p e l q K d r : ℕ} (hl : 0<l) (hq : 2≤q) (he : e≤1)
    (hP : p+e=q*l) (hpK : K+3≤p)
    (hbudget : (p+e)*(d+1)≤K*l) (hr : r≤d)
    (hstripe : 2*d-r≤p) (hgt : d<p) :
    ∃ A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l),
      ∃ W : (Fin (d-r)⊕Fin r)→Fin p→ℂ, ∃ s₀ s₁ : ℂ,
      Function.Injective A.slope ∧ (∀ h,A.slope h≠0) ∧
      (∀ h,A.slope h≠s₀) ∧ s₀≠s₁ ∧
      (∀ b : Fin p,A.slope (.inl b)≠s₁) ∧
      (∀ t : Fin e,A.slope (.inr t)=s₁) ∧
      (∀ a,∑ b,W a b=0) ∧
      LinearIndependent ℂ (longLiteralFamily1520 A W) ∧
      Function.Surjective (Matrix.of (fun i h=>A.y h i)).mulVec ∧
      LinearIndependent ℂ (Sum.elim
        (fun (a : Fin (d-r)) b=>slopeDiagonal0113 A.slope s₁ (.inl b)*W (.inl a) b) W) ∧
      LinearIndependent ℂ (Sum.elim
        (fun (a : Fin (d-r)) b=>slopeDiagonal0113 A.slope s₁ (.inl b)*W (.inl a) b)
        (fun a b=>slopeDiagonal0113 A.slope s₀ (.inl b)*W a b)) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  obtain ⟨A0,V,hSl,hNZ,_,hV,hRank⟩:=
    x2_long_aligned_columns1520 hl hq he hP hpK hbudget
  have hStar : ∃ s₁ : ℂ,(∀ b : Fin p,A0.slope (.inl b)≠s₁) ∧
      (∀ t : Fin e,A0.slope (.inr t)=s₁) := by
    by_cases hE : 0<e
    · let t : Fin e := ⟨0,hE⟩
      refine ⟨A0.slope (.inr t),?_ ,?_⟩
      · intro b h
        exact Sum.inl_ne_inr (hSl h)
      · intro u
        have hu : u=t := Fin.ext (by have := u.isLt;dsimp [t];omega)
        rw [hu]
    · obtain ⟨s,hS⟩ := Infinite.exists_notMem_finset
          (Finset.univ.image fun b : Fin p=>A0.slope (.inl b))
      refine ⟨s,?_ ,?_⟩
      · intro b hb
        apply hS
        exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb⟩
      · intro t
        exact False.elim (hE (lt_of_le_of_lt (Nat.zero_le _) t.isLt))
  obtain ⟨s₁,h1,hstar⟩ := hStar
  obtain ⟨s₀,hS0⟩ := Infinite.exists_notMem_finset
    (insert s₁ (Finset.univ.image A0.slope))
  have h0 : ∀ h,A0.slope h≠s₀ := by
    intro h hh
    exact hS0 (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨h,Finset.mem_univ _,hh⟩))
  have ha : s₀≠s₁ := fun h=>hS0 (Finset.mem_insert.mpr (Or.inl h))
  let T := Fin (d-r)⊕Fin r
  let f : T≃Fin d := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr))
  let W0 : T→Fin p→ℂ := V ∘ f
  let sub : Fin (d-r)↪T := ⟨Sum.inl,Sum.inl_injective⟩
  let ds : Fin p→ℂ := fun b=>slopeDiagonal0113 A0.slope s₁ (.inl b)
  let d0 : Fin p→ℂ := fun b=>slopeDiagonal0113 A0.slope s₀ (.inl b)
  obtain ⟨W1,hMass1,hS1,hS01⟩ :=
    x2_long_stripe_guard1520 hr hstripe hgt A0.slope s₀ s₁ hSl
      (fun b=>h0 (.inl b)) h1 ha
  let F := Equiv.sumCongr (Equiv.refl (Fin p⊕Fin e))
    (Equiv.prodCongr f (Equiv.refl (Fin p⊕Fin e)))
  have hRead : longLiteralFamily1520 A0 W0 = longPrimaryColumns1520 A0 V ∘ F := by
    funext h
    cases h <;> rfl
  have hRank0 : LinearIndependent ℂ (longLiteralFamily1520 A0 W0) := by
    rw [hRead]
    exact hRank.comp _ F.injective
  have hKp : K≤p := by omega
  let sel : Fin K↪Fin p⊕Fin e :=
    ⟨fun i=>Sum.inl (Fin.castLE hKp i),Sum.inl_injective.comp (Fin.castLE_injective hKp)⟩
  let Y1 : Fin p⊕Fin e→Fin K→ℂ := fun h i=>if h=sel i then 1 else 0
  have hY1 : Function.Surjective (Matrix.of (fun i h=>Y1 h i)).mulVec := by
    intro y
    let v : Fin p⊕Fin e→ℂ := fun h=>∑ i : Fin K,if h=sel i then y i else 0
    refine ⟨v,?_⟩
    funext i
    change (∑ h,(if h=sel i then (1:ℂ) else 0)*v h)=y i
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,v]
    have hh (j : Fin K) : sel i=sel j ↔ i=j := sel.injective.eq_iff
    simp only [hh,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  obtain ⟨A,W,hAS,hAV,hAZ,hMass,hRankA,hY,hS,hS0⟩ :=
    x2_long_affine_common1520 A0 W0 W1 Y1 sub ds d0
      (fun a=>hV (f a)) hMass1 hRank0 hY1 hS1 hS01
  refine ⟨A,W,s₀,s₁,?_ ,?_ ,?_ ,ha,?_ ,?_ ,hMass,hRankA,hY,?_ ,?_⟩
  · rw [hAS];exact hSl
  · rw [hAS];exact hNZ
  · rw [hAS];exact h0
  · rw [hAS];exact h1
  · rw [hAS];exact hstar
  · rw [hAS];exact hS
  · rw [hAS];exact hS0

#print axioms x2_long_aligned_common_coefficients1520
end RectangularH3.X2
