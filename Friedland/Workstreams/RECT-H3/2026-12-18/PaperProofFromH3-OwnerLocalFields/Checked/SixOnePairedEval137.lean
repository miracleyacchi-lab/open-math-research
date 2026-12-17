import SixOneTailNullity135
import SixOneBinDivisibility133
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! The paired evaluation kernel of the actual bin tests is linearly
equivalent to the previously verified paired H-polynomial kernel. -/
namespace RectangularH3.FirstAxes.SixOne

open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {ell m : ℕ}

abbrev BinPair (F : Type*) [Semiring F] (ell : ℕ) :=
  BinVec F ell × BinVec F ell

def degreeBound (n : ℕ) : Submodule F (BinVec F ell) :=
  ⨅ j : Fin ell, (degreeLT F n).comap (LinearMap.proj j)

def pairedBinShape (q : ℕ) (long : Bool) : Submodule F (BinPair F ell) :=
  ((degreeBound (q+1)).prod (degreeBound (q+1+(if long then 1 else 0)))) ⊓
    ⨅ j : Fin ell, LinearMap.ker
      (((lcoeff F q).comp (LinearMap.proj j)).comp (LinearMap.fst F _ _) -
        ((lcoeff F 0).comp (LinearMap.proj j)).comp (LinearMap.snd F _ _))

def rootRow (x : F) (z : Fin ell → F) : BinVec F ell →ₗ[F] F :=
  ∑ j, z j • ((Polynomial.leval x).comp (LinearMap.proj j))

theorem rootRow_apply (x : F) (z : Fin ell → F) (f : BinVec F ell) :
    rootRow x z f = ∑ j, z j*(f j).eval x := by
  simp [rootRow]

def pairedEvalKernel (t : Fin m → F) (z : Fin m → Fin ell → F)
    (q : ℕ) (long : Bool) : Submodule F (BinPair F ell) :=
  pairedBinShape q long ⊓
    ⨅ i : Fin m,
      LinearMap.ker ((rootRow (t i) (z i)).comp (LinearMap.fst F _ _)) ⊓
        LinearMap.ker ((rootRow (t i) (z i)).comp (LinearMap.snd F _ _))

theorem pairedEvalKernel_mem (t : Fin m → F) (z : Fin m → Fin ell → F)
    (q : ℕ) (long : Bool) (f : BinPair F ell) :
    f ∈ pairedEvalKernel t z q long ↔ f∈pairedBinShape q long ∧
      ∀ i, (∑ j,z i j*(f.1 j).eval (t i))=0 ∧
        (∑ j,z i j*(f.2 j).eval (t i))=0 := by
  simp [pairedEvalKernel, rootRow_apply]

variable [NeZero ell]

def binPairAction (v : Fin ell) (u : Fin ell → F) (q : ℕ) :
    BinPair F ell →ₗ[F] BinPair F ell :=
  (binAction v u q).prodMap (binAction v u q)

theorem twoBinKernel_iff_pairShape (v : Fin ell) (u : Fin ell → F) (q : ℕ)
    (long : Bool) (g : BinPair F ell) :
    g ∈ twoBinKernel v u q long ↔ binPairAction v u q g ∈ pairedBinShape q long := by
  simp [twoBinKernel, pairedBinShape, binPairAction, degreeBound, binDegreeSub, binRead]

/-- Same evaluation marks in both bins; no freeness of the two z-rosters
is used. A single actual corank-one image condition at each knot suffices. -/
theorem paired_eval_iff_actual_H
    (v : Fin ell) (u : Fin ell → F) (q : ℕ) (long : Bool)
    (t : Fin m → F) (z : Fin m → Fin ell → F) (ht : Function.Injective t)
    (c : F) (hc : c≠0)
    (hdet : (binH (Equiv.addRight v) u (splitExp q v)).det =
      C c * ∏ i, (X-C (t i)))
    (hrow : ∀ i (y : Fin ell → F), (∑ j,z i j*y j)=0 ↔
      ∃ x, (evalMatrix (t i) (binH (Equiv.addRight v) u (splitExp q v))).mulVec x = y)
    (f : BinPair F ell) :
    f ∈ pairedEvalKernel t z q long ↔
      ∃ g : twoBinKernel v u q long, binPairAction v u q g.val=f := by
  let H := binH (Equiv.addRight v) u (splitExp q v)
  constructor
  · intro hf
    obtain ⟨hs,hr⟩ := (pairedEvalKernel_mem t z q long f).mp hf
    obtain ⟨g₁,h₁⟩ := (bin_polynomial_image_iff H f.1 t ht c hc hdet).mp
      (fun i => (hrow i _).mp (hr i).1)
    obtain ⟨g₂,h₂⟩ := (bin_polynomial_image_iff H f.2 t ht c hc hdet).mp
      (fun i => (hrow i _).mp (hr i).2)
    have hg : binPairAction v u q (g₁,g₂)=f := Prod.ext h₁ h₂
    refine ⟨⟨(g₁,g₂),(twoBinKernel_iff_pairShape v u q long _).mpr ?_⟩,hg⟩
    rwa [hg]
  · rintro ⟨g,hg⟩
    apply (pairedEvalKernel_mem t z q long f).mpr
    have hs := (twoBinKernel_iff_pairShape v u q long _).mp g.property
    rw [hg] at hs
    refine ⟨hs,fun i => ⟨(hrow i _).mpr ?_,(hrow i _).mpr ?_⟩⟩
    · exact (bin_polynomial_image_iff H f.1 t ht c hc hdet).mpr
        ⟨g.val.1,congrArg Prod.fst hg⟩ i
    · exact (bin_polynomial_image_iff H f.2 t ht c hc hdet).mpr
        ⟨g.val.2,congrArg Prod.snd hg⟩ i

theorem binAction_injective_of_positive (v : Fin ell) (u : Fin ell → F) (q : ℕ)
    (hq : 0<q) (hu : ∀ i,u i≠0) :
    Function.Injective (binAction v u q) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro g hg
  apply cyclic_short_bin_zero (Equiv.addRight v) u (splitExp q v) hu
    (binAction v u q g) g (n := 1) (by decide)
  · simp [hg]
  · intro i
    unfold splitExp
    split <;> omega
  · exact binH_apply (Equiv.addRight v) u (splitExp q v) g

theorem paired_eval_H_equiv
    (v : Fin ell) (u : Fin ell → F) (q : ℕ) (long : Bool)
    (t : Fin m → F) (z : Fin m → Fin ell → F) (ht : Function.Injective t)
    (c : F) (hc : c≠0) (hq : 0<q) (hu : ∀ i,u i≠0)
    (hdet : (binH (Equiv.addRight v) u (splitExp q v)).det =
      C c * ∏ i, (X-C (t i)))
    (hrow : ∀ i (y : Fin ell → F), (∑ j,z i j*y j)=0 ↔
      ∃ x, (evalMatrix (t i) (binH (Equiv.addRight v) u (splitExp q v))).mulVec x = y) :
    Nonempty ((twoBinKernel v u q long) ≃ₗ[F] (pairedEvalKernel t z q long)) := by
  let T : twoBinKernel v u q long →ₗ[F] pairedEvalKernel t z q long :=
    ((binPairAction v u q).comp (twoBinKernel v u q long).subtype).codRestrict _
      (fun g => (paired_eval_iff_actual_H v u q long t z ht c hc hdet hrow _).mpr ⟨g,rfl⟩)
  refine ⟨LinearEquiv.ofBijective T ⟨?_,?_⟩⟩
  · intro g g' h
    have hb : binPairAction v u q g.val=binPairAction v u q g'.val :=
      congrArg Subtype.val h
    have hi := binAction_injective_of_positive v u q hq hu
    apply Subtype.ext
    exact Prod.ext (hi (congrArg Prod.fst hb)) (hi (congrArg Prod.snd hb))
  · intro f
    obtain ⟨g,hg⟩ := (paired_eval_iff_actual_H v u q long t z ht c hc hdet hrow _).mp f.property
    exact ⟨g,Subtype.ext hg⟩

theorem paired_eval_finrank_le
    (v : Fin ell) (u : Fin ell → F) (q : ℕ) (long : Bool)
    (t : Fin m → F) (z : Fin m → Fin ell → F) (ht : Function.Injective t)
    (c : F) (hc : c≠0) (hq : 0<q) (hu : ∀ i,u i≠0)
    (hdet : (binH (Equiv.addRight v) u (splitExp q v)).det =
      C c * ∏ i, (X-C (t i)))
    (hrow : ∀ i (y : Fin ell → F), (∑ j,z i j*y j)=0 ↔
      ∃ x, (evalMatrix (t i) (binH (Equiv.addRight v) u (splitExp q v))).mulVec x = y)
    (hh : long=true → ell≤v.val+v.val) :
    Module.finrank F (pairedEvalKernel t z q long) ≤ ell-tailCut v long := by
  obtain ⟨e⟩ := paired_eval_H_equiv v u q long t z ht c hc hq hu hdet hrow
  rw [← e.finrank_eq]
  exact twoBinKernel_finrank_le v u hq hu long hh

#print axioms paired_eval_iff_actual_H
#print axioms paired_eval_H_equiv
#print axioms paired_eval_finrank_le

end
end RectangularH3.FirstAxes.SixOne

