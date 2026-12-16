import LimitFullG59
import ReservedDualG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c r : ℕ}
abbrev OldY (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (i : Fin a) :=
  fun s : Inc r e i => yOld p s.val.1
abbrev OldZ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (i : Fin a) :=
  fun s : Inc r e i => zOld p s.val.1

def realPair (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (anchor : Fin a → Fin a)
    (hy : ∀ i, LinearIndependent ℂ (OldY e p i)) (hz : ∀ i, LinearIndependent ℂ (OldZ e p i))
    (i l j : Fin a) (s₀ : Inc r e i)
    (Hy : Vec b →ₗ[ℂ] ℂ) (Hz : Vec c →ₗ[ℂ] ℂ) :=
  let α := (slope j-slope l)/(slope j-slope i)
  let H := hardMatrix (OldY e p i) (OldZ e p i) (hy i) (hz i) i (anchor i)
  let L := hardMatrix (OldY e p l) (OldZ e p l) (hy l) (hz l) l (anchor l)
  let Q := crossed i (anchor i) Hy Hz α α
      (fun (f : Resid b c (Inc r e l) (Inc r e l)) => f.elim (qmap _ (hy l) (yOld p s₀.val.1)) 0)
      (fun (f : Resid b c (Inc r e l) (Inc r e l)) => f.elim 0 (qmap _ (hz l) (zOld p s₀.val.1)))
  Matrix.fromBlocks H 0 Q L

structure MatchedEta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (anchor : Fin a → Fin a)
    (hy : ∀ i, LinearIndependent ℂ (OldY e p i)) (hz : ∀ i, LinearIndependent ℂ (OldZ e p i))
    (l : Fin a) where
  i : Fin a
  j : Fin a
  s : Inc r e i
  hj : e s.val.1 (!s.val.2)=j
  hjl : j ≠ l
  moved : R s.val.1=some l
  alone : ∀ t : Inc r e i, t ≠ s → R t.val.1=none
  Hy : Vec b →ₗ[ℂ] ℂ
  Hz : Vec c →ₗ[ℂ] ℂ
  coeffY : ∀ t : Inc r e i, Hy (yOld p t.val.1) = if t=s then 1 else 0
  coeffZ : ∀ t : Inc r e i, Hz (zOld p t.val.1) = if t=s then 1 else 0
  checked : Function.Surjective ((realPair e p anchor hy hz i l j s Hy Hz).map
    (eval (freezeTilt p))).mulVec

/-- Actual simultaneous η lifting of all hard row tests into the true
quotient, then joining the separate old-core rank open. No independent
per-row η choices and no formal tangent directions are used. -/
theorem hard_eta_lift (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true)
    (anchor : Fin a → Fin a) (hanchor : ∀ i, anchor i ≠ i)
    (hy : ∀ i, LinearIndependent ℂ (OldY e p i)) (hz : ∀ i, LinearIndependent ℂ (OldZ e p i))
    (high : Fin a → Bool)
    (hhigh : ∀ i, high i = true → Function.Surjective
      ((hardMatrix (OldY e p i) (OldZ e p i) (hy i) (hz i) i (anchor i)).map
        (eval (freezeTilt p))).mulVec)
    (hlow : ∀ l, high l = false → Function.Injective
      ((hardMatrix (OldY e p l) (OldZ e p l) (hy l) (hz l) l (anchor l)).map
        (eval (freezeTilt p))).mulVec)
    (hold : ∀ l, high l = false →
      Fintype.card (Resid b c (Inc r e l) (Inc r e l)) = Fintype.card (Diff l (anchor l))+1)
    (hm : ∀ l, high l = false → MatchedEta e R p anchor hy hz l)
    (hcore : ComplexSpan a b c r) :
    ComplexSpan a (b+2) (c+2) (r+a) := by
  classical
  apply lift_of_LEta e R p _ hcore
  apply LEta_full_of_strips e R p anchor hanchor
  intro l
  let L := (hardMatrix (OldY e p l) (OldZ e p l) (hy l) (hz l) l (anchor l)).map (eval (freezeTilt p))
  cases he : high l
  · let d := hm l he
    obtain ⟨U,V,hUV,hout⟩ := pair_to_eta e R p h d.i (anchor d.i) l (anchor l) d.j
      (hanchor d.i) d.s d.hj d.hjl d.moved d.alone (hy d.i) (hz d.i) (hy l) (hz l)
        d.Hy d.Hz d.coeffY d.coeffZ (hold l he) d.checked
    let W := Sum.elim (qmap _ (hy l) U) (qmap _ (hz l) V)
    obtain ⟨F,hFW,hF⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hout inferInstance
    have hnull (u : Diff l (anchor l) → ℂ) : F (L.mulVec u) = 0 := by
      have hh := Submodule.mem_map_of_mem
        (show L.mulVec u ∈ LinearMap.range L.mulVecLin from ⟨u,rfl⟩) (f := F)
      rwa [hF,Submodule.mem_bot] at hh
    exact all_strips_of_aug h l (anchor l) (hanchor l) (hy l) (hz l) U V hUV
      (aug_surj L W F (hlow l he) (hold l he) hnull hFW)
  · have h0 : support l (strip (0 : Vec b) (0 : Vec c)) ∈ LEta e R p := by
      convert (LEta e R p).zero_mem using 1
      funext i q
      rcases q with ⟨_,_⟩ | ⟨_,f⟩ | ⟨f,_⟩ <;> by_cases hh : i=l <;> simp [support,strip,hh]
    apply all_strips_of_aug h l (anchor l) (hanchor l) (hy l) (hz l) 0 0 h0
    intro x
    obtain ⟨u,hu⟩ := hhigh l he x
    refine ⟨fun j => j.elim 0 u,?_⟩
    rw [aug_eval]
    simpa using hu

#print axioms hard_eta_lift
end
end RectangularH3.G59
