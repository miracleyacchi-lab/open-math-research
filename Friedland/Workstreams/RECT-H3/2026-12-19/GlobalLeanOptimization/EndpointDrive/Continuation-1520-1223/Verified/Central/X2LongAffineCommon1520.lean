import X2GenericRankOrbits0113
import X2LiteralDonor0134
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace RectangularH3.X2
open scoped BigOperators
open Matrix MvPolynomial Module Submodule RectangularH3.Contact

noncomputable def longAffine1520 (a b : ℂ) : MvPolynomial Unit ℂ :=
  C a + X () * (C b-C a)

@[simp] theorem long_affine_eval1520 (a b : ℂ) (x : Unit→ℂ) :
    eval x (longAffine1520 a b)=a+x ()*(b-a) := by simp [longAffine1520]

/-- A full-column-rank witness on the actual common polynomial line. -/
private theorem long_generic_col_li1520 {I D σ : Type*} [Fintype I] [Fintype D]
    (M : Matrix I D (MvPolynomial σ ℂ)) (x₀ : σ→ℂ)
    (h : LinearIndependent ℂ (M.map (eval x₀)).col) :
    Generic (fun x : σ→ℂ => LinearIndependent ℂ (M.map (eval x)).col) := by
  have hr : (M.map (eval x₀)).rank=Fintype.card D := by
    rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card h]
  apply (generic_rank_at_least_witness_0113 M x₀).mono
  intro x hx
  apply (linearIndependent_iff_card_eq_finrank_span).mpr
  change Fintype.card D=finrank ℂ (span ℂ (Set.range (M.map (eval x)).col))
  rw [←Matrix.rank_eq_finrank_span_cols]
  rw [hr] at hx
  exact (le_antisymm (Matrix.rank_le_card_width _) hx).symm

noncomputable def longLiteralFamily1520 {B E D I J : Type*} [Fintype B]
    (A : LiteralDonor0134 ℂ B E I J) (W : D→B→ℂ) :
    (B⊕E)⊕(D×(B⊕E))→(I×J→ℂ) :=
  Sum.elim (ordinary0134 A) (fun ah=>primaryDifference0134 A ah.2 (W ah.1))

/-- V24 §8.49–50: keep the SAME original literal slopes, velocities
and third factors of the long-primary rank witness. The free second
vectors and basic-only coefficient basis are simultaneously perturbed
on one polynomial line. The stripe endpoint supplies the diagonal
intersection guards; the other endpoint supplies full primary column
independence. Each is a principal open on this very same line.
Both W endpoints have zero basic mass, which is preserved identically. -/
theorem x2_long_affine_common1520
    {B E D R I J : Type*} [Fintype B] [Fintype E] [Fintype D] [Fintype R]
    [Fintype I] [Fintype J]
    (A0 : LiteralDonor0134 ℂ B E I J) (W0 W1 : D→B→ℂ)
    (Y1 : B⊕E→I→ℂ) (sub : R↪D) (ds d0 : B→ℂ)
    (hMass0 : ∀ a,∑ b,W0 a b=0) (hMass1 : ∀ a,∑ b,W1 a b=0)
    (hRank0 : LinearIndependent ℂ (longLiteralFamily1520 A0 W0))
    (hY1 : Function.Surjective (Matrix.of (fun (i : I) (h : B⊕E)=>Y1 h i)).mulVec)
    (hS1 : LinearIndependent ℂ (Sum.elim
      (fun (a : R) b=>ds b*W1 (sub a) b) W1))
    (hS01 : LinearIndependent ℂ (Sum.elim
      (fun (a : R) b=>ds b*W1 (sub a) b) (fun (a : D) b=>d0 b*W1 a b))) :
    ∃ A : LiteralDonor0134 ℂ B E I J, ∃ W : D→B→ℂ,
      A.slope=A0.slope ∧ A.speed=A0.speed ∧ A.z=A0.z ∧
      (∀ a,∑ b,W a b=0) ∧
      LinearIndependent ℂ (longLiteralFamily1520 A W) ∧
      Function.Surjective (Matrix.of (fun (i : I) (h : B⊕E)=>A.y h i)).mulVec ∧
      LinearIndependent ℂ (Sum.elim (fun (a : R) b=>ds b*W (sub a) b) W) ∧
      LinearIndependent ℂ (Sum.elim
        (fun (a : R) b=>ds b*W (sub a) b) (fun (a : D) b=>d0 b*W a b)) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  let Wp (a : D) (b : B) := longAffine1520 (W0 a b) (W1 a b)
  let Yp (h : B⊕E) (i : I) := longAffine1520 (A0.y h i) (Y1 h i)
  let W (x : Unit→ℂ) : D→B→ℂ := fun a b=>eval x (Wp a b)
  let A (x : Unit→ℂ) : LiteralDonor0134 ℂ B E I J :=
    ⟨A0.slope,A0.speed,fun h i=>eval x (Yp h i),A0.z⟩
  let M : Matrix (I×J) ((B⊕E)⊕(D×(B⊕E))) (MvPolynomial Unit ℂ) :=
    fun ij c=>match c with
    | .inl h=>Yp h ij.1 * C (A0.z h ij.2)
    | .inr ah=>(∑ b : B,Wp ah.1 b *
        C ((A0.speed (.inl b)-A0.speed ah.2)/(A0.slope (.inl b)-A0.slope ah.2)) *
        Yp (.inl b) ij.1)*C (A0.z ah.2 ij.2)
  let S : Matrix B (R⊕D) (MvPolynomial Unit ℂ) :=
    fun b a=>Sum.elim (fun t=>C (ds b)*Wp (sub t) b) (fun a=>Wp a b) a
  let S0 : Matrix B (R⊕D) (MvPolynomial Unit ℂ) :=
    fun b a=>Sum.elim (fun t=>C (ds b)*Wp (sub t) b) (fun a=>C (d0 b)*Wp a b) a
  let Y : Matrix I (B⊕E) (MvPolynomial Unit ℂ) := fun i h=>Yp h i
  have hM (x : Unit→ℂ) : (M.map (eval x)).col=longLiteralFamily1520 (A x) (W x) := by
    funext a ij
    cases a with
    | inl h =>
      change eval x (Yp h ij.1 * C (A0.z h ij.2)) = _
      simp [longLiteralFamily1520,ordinary0134,A]
    | inr ah =>
      change eval x ((∑ b : B,Wp ah.1 b *
        C ((A0.speed (.inl b)-A0.speed ah.2)/(A0.slope (.inl b)-A0.slope ah.2)) *
        Yp (.inl b) ij.1)*C (A0.z ah.2 ij.2))=_
      simp [longLiteralFamily1520,primaryDifference0134,A,W]
  have hS (x : Unit→ℂ) : (S.map (eval x)).col =
      Sum.elim (fun (a : R) b=>ds b*W x (sub a) b) (W x) := by
    funext a b
    cases a with
    | inl a =>
      change eval x (C (ds b)*Wp (sub a) b)=ds b*eval x (Wp (sub a) b)
      simp
    | inr a => rfl
  have hS0 (x : Unit→ℂ) : (S0.map (eval x)).col =
      Sum.elim (fun (a : R) b=>ds b*W x (sub a) b) (fun (a : D) b=>d0 b*W x a b) := by
    funext a b
    cases a with
    | inl a =>
      change eval x (C (ds b)*Wp (sub a) b)=ds b*eval x (Wp (sub a) b)
      simp
    | inr a =>
      change eval x (C (d0 b)*Wp a b)=d0 b*eval x (Wp a b)
      simp
  have hY (x : Unit→ℂ) : Y.map (eval x)=Matrix.of (fun i h=>(A x).y h i) := rfl
  have hA0 : A (fun _=>0)=A0 := by
    cases A0
    simp [A,Yp]
  have hW0 : W (fun _=>0)=W0 := by
    funext a b
    simp [W,Wp]
  have hW1 : W (fun _=>1)=W1 := by
    funext a b
    simp [W,Wp]
  have hAy1 : (A (fun _=>1)).y=Y1 := by
    funext h i
    simp [A,Yp]
  have gM := long_generic_col_li1520 M (fun _=>0) (by rwa [hM,hA0,hW0])
  have gS := long_generic_col_li1520 S (fun _=>1) (by rwa [hS,hW1])
  have gS0 := long_generic_col_li1520 S0 (fun _=>1) (by rwa [hS0,hW1])
  have gY := generic_surjective Y ⟨fun _=>1,by rwa [hY,hAy1]⟩
  obtain ⟨x,⟨⟨⟨hm,hy⟩,hs⟩,hs0⟩⟩ := (((gM.and gY).and gS).and gS0).nonempty
  refine ⟨A x,W x,rfl,rfl,rfl,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro a
    simp only [W,Wp,long_affine_eval1520,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_sub_distrib,hMass0 a,hMass1 a,sub_self,mul_zero,add_zero]
  · rwa [hM] at hm
  · rwa [hY] at hy
  · rwa [hS] at hs
  · rwa [hS0] at hs0

#print axioms x2_long_affine_common1520
end RectangularH3.X2
