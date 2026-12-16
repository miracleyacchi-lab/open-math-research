import HardEtaGlobalG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c r : ℕ}

def putTilt (p : Par a b c r → ℂ) (t : TiltPar a b c → ℂ) : Par a b c r → ℂ :=
  fun (s,l) => s.elim (fun i => p (.inl i,l)) (fun i => t (i,l))

/-- Fixed matched graph and genuine old marks. Fields are precisely the
old-label constraints established by the balanced construction and
simultaneous hard_old_marks; no tilt or eta choices are included. -/
structure HardSetup (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (high : Fin a → Bool) (l : Fin a) where
  i : Fin a
  j : Fin a
  s : Inc r e i
  highDonor : high i = true
  hj : e s.val.1 (!s.val.2)=j
  hjl : j ≠ l
  moved : R s.val.1=some l
  alone : ∀ t : Inc r e i, t ≠ s → R t.val.1 = none
  Hy : Vec b →ₗ[ℂ] ℂ
  Hz : Vec c →ₗ[ℂ] ℂ
  coeffY : ∀ t : Inc r e i, Hy (yOld p t.val.1) = if t=s then 1 else 0
  coeffZ : ∀ t : Inc r e i, Hz (zOld p t.val.1) = if t=s then 1 else 0
  w : Vec b
  hwH : w ∈ oldSpace (OldY e p i)
  hwL : w ∈ oldSpace (OldY e p l)
  hHy : Hy w ≠ 0
  hnew : yOld p s.val.1 ∉ oldSpace (OldY e p l)

theorem hard_graph_lift (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p0 : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (ha : 4 ≤ a)
    (anchor : Fin a → Fin a) (hanchor : ∀ i, anchor i ≠ i)
    (hy : ∀ i, LinearIndependent ℂ (OldY e p0 i)) (hz : ∀ i, LinearIndependent ℂ (OldZ e p0 i))
    (high : Fin a → Bool)
    (hd : ∀ i, (b-Fintype.card (Inc r e i))+(c-Fintype.card (Inc r e i)) =
      if high i then a-3 else a-1)
    (setup : ∀ l, high l = false → HardSetup e R p0 high l)
    (hcore : ComplexSpan a b c r) :
    ComplexSpan a (b+2) (c+2) (r+a) := by
  classical
  have gD := hard_rows_joint (OldY e p0) (OldZ e p0) hy hz anchor hanchor high hd ha
  have gP : Contact.Generic (fun t : TiltPar a b c → ℂ => ∀ l (hl : high l=false),
      let d := setup l hl
      Function.Surjective ((realPair e p0 anchor hy hz d.i l d.j d.s d.Hy d.Hz).map (eval t)).mulVec) := by
    apply Contact.generic_forall
    intro l
    by_cases hl : high l=false
    · let d := setup l hl
      have hj : d.j ≠ d.i := by
        have hs := d.s.property
        cases hh : d.s.val.2
        · simp only [hh] at hs
          have hb : e d.s.val.1 true = d.j := by simpa only [hh,Bool.not_false] using d.hj
          exact fun hn => h d.s.val.1 (hs.trans (hb.trans hn).symm)
        · simp only [hh] at hs
          have hb : e d.s.val.1 false = d.j := by simpa only [hh,Bool.not_true] using d.hj
          exact fun hn => h d.s.val.1 ((hb.trans hn).trans hs.symm)
      have hα : (slope d.j-slope l)/(slope d.j-slope d.i) ≠ 0 :=
        div_ne_zero (slope_sub_ne d.hjl) (slope_sub_ne hj)
      have hH := hd d.i
      have hL := hd l
      rw [d.highDonor] at hH
      rw [hl] at hL
      have hg := pair_open (OldY e p0 d.i) (OldZ e p0 d.i) (OldY e p0 l) (OldZ e p0 l)
        (hy d.i) (hz d.i) (hy l) (hz l) d.i (anchor d.i) l (anchor l) (hanchor d.i)
        (hanchor l) ha hH hL (yOld p0 d.s.val.1) (zOld p0 d.s.val.1) d.hnew
        d.Hy d.Hz d.w d.hwH d.hwL d.hHy ((slope d.j-slope l)/(slope d.j-slope d.i)) ((slope d.j-slope l)/(slope d.j-slope d.i)) hα
      exact Contact.Generic.mono hg fun _ hp _ => hp
    · refine ⟨1,one_ne_zero,?_⟩
      intro t _ hh
      exact False.elim (hl hh)
  obtain ⟨t,hD,hP⟩ := (Contact.Generic.and gD gP).nonempty
  let p := putTilt p0 t
  have ht : freezeTilt p = t := by funext ⟨i,k⟩; rfl
  apply hard_eta_lift e R p h anchor hanchor hy hz high _ _ _ _ hcore
  · intro i hi
    have hh := hD i
    rw [hi] at hh
    rw [ht]
    change Function.Surjective ((hardMatrix (OldY e p0 i) (OldZ e p0 i) (hy i) (hz i) i (anchor i)).map (eval t)).mulVec
    simpa only [Bool.true_eq, Bool.false_eq_true, ↓reduceIte] using hh
  · intro i hi
    have hh := hD i
    rw [hi] at hh
    rw [ht]
    change Function.Injective ((hardMatrix (OldY e p0 i) (OldZ e p0 i) (hy i) (hz i) i (anchor i)).map (eval t)).mulVec
    simpa only [Bool.true_eq, Bool.false_eq_true, ↓reduceIte] using hh
  · intro l hl
    have hh := hd l
    rw [hl] at hh
    have eL := (Fintype.card_congr (diffLabel l _ (hanchor l))).symm
    simp only [Fintype.card_fin] at eL
    simp only [Resid,Fintype.card_sum,Fintype.card_fin,eL]
    simp at hh
    omega
  · intro l hl
    let d := setup l hl
    refine ⟨d.i,d.j,d.s,d.hj,d.hjl,d.moved,d.alone,d.Hy,d.Hz,d.coeffY,d.coeffZ,?_⟩
    rw [ht]
    exact hP l hl

#print axioms hard_graph_lift
end
end RectangularH3.G59
