import ResearchVerification.Friedland.RectH2.SharedColumnGluing

/-! Pinned c8501590fc9141b0284fc1a4922fe5e88107041e,
common-column-amplification/PROOF.md §1.
The separate diagonal and cross witnesses are pulled back to the SAME
polynomial parameter space of the supported factor tuples. A product
of finitely many nonzero polynomials gives one common tuple. Combined
with SharedColumnGluing.glue_at this is the general shared-column
amplification theorem of the original proof. -/
namespace ResearchVerification.Friedland.RectH2.SharedColumnOpen

open scoped BigOperators
open Matrix MvPolynomial PartialTangent AdjacentCross SharedColumnGluing

abbrev Param (G I S : Type) (B C R : G → Type) :=
  Sigma fun g => Col I (B g) (C g ⊕ S) (R g)

section Coordinates
variable {G I S : Type} {B C R : G → Type}

def px (p : Param G I S B C R → ℂ) (g : G) (t : R g) (i : I) : ℂ :=
  p ⟨g,(t,.inl i)⟩

def py (p : Param G I S B C R → ℂ) (g : G) (t : R g) (j : B g) : ℂ :=
  p ⟨g,(t,.inr (.inl j))⟩

def pz (p : Param G I S B C R → ℂ) (g : G) (t : R g) (k : C g ⊕ S) : ℂ :=
  p ⟨g,(t,.inr (.inr k))⟩

end Coordinates

section Witnesses
variable {G I S : Type} {B C R : G → Type}
  [Fintype I] [Fintype S] [DecidableEq G]
  [∀ g, Fintype (B g)] [∀ g, Fintype (C g)] [∀ g, Fintype (R g)]
  [∀ g, DecidableEq (B g)] [∀ g, DecidableEq (C g)]

/-- Each original diagonal condition gives a nonzero polynomial on
the common space, because a local witness extends by zero to all
other supported groups. -/
theorem diagonal_certificate (g : G)
    (hd : ActualSpan I (B g) (C g ⊕ S) (R g)) :
    ∃ Q : MvPolynomial (Param G I S B C R) ℂ,Q≠0 ∧
      ∀ p, eval p Q≠0 → At (fun _ : R g => true)
        (px p g) (py p g) (pz p g) := by
  classical
  let P := Param G I S B C R
  let xp (t : R g) (i : I) : MvPolynomial P ℂ := X ⟨g,(t,.inl i)⟩
  let yp (t : R g) (j : B g) : MvPolynomial P ℂ := X ⟨g,(t,.inr (.inl j))⟩
  let zp (t : R g) (k : C g ⊕ S) : MvPolynomial P ℂ := X ⟨g,(t,.inr (.inr k))⟩
  let D := matrix (fun _ : R g => true) xp yp zp
  obtain ⟨x,y,z,hs⟩ := hd
  have hat : At (fun _ : R g => true) x y z := by
    intro T
    obtain ⟨u,v,w,h⟩ := hs T
    refine ⟨u,v,w,?_⟩
    intro i j k
    simpa only [if_true] using h i j k
  let p : P → ℂ := fiber g (pack x y z)
  have hx : (fun t i => eval p (xp t i))=x := by
    funext t i
    simp [xp,p,fiber_same,pack]
  have hy : (fun t j => eval p (yp t j))=y := by
    funext t j
    simp [yp,p,fiber_same,pack]
  have hz : (fun t k => eval p (zp t k))=z := by
    funext t k
    simp [zp,p,fiber_same,pack]
  have hsur : Function.Surjective (D.map (eval p)).mulVec := by
    change Function.Surjective ((matrix (fun _ : R g => true) xp yp zp).map
      (eval p)).mulVec
    rw [eval_matrix,hx,hy,hz]
    exact (at_iff_surjective _ _ _ _).mp hat
  obtain ⟨Q,hQ,hcert⟩ := CommonBorderGlue.surjectivity_polynomial D p hsur
  refine ⟨Q,hQ,?_⟩
  intro p' hp'
  apply (at_iff_surjective _ _ _ _).mpr
  have H := hcert p' hp'
  change Function.Surjective ((matrix (fun _ : R g => true) xp yp zp).map
    (eval p')).mulVec at H
  rw [eval_matrix] at H
  change Function.Surjective
    (matrix (fun _ : R g => true)
      (fun t i => p' ⟨g,(t,.inl i)⟩)
      (fun t j => p' ⟨g,(t,.inr (.inl j))⟩)
      (fun t k => p' ⟨g,(t,.inr (.inr k))⟩)).mulVec
  simpa only [xp,yp,zp,eval_X] using H

omit [Fintype S] in
/-- Distinct groups have disjoint parameter coordinates, so each
original cross witness also extends to the same parameter space.
Shared columns in the other group's third factor are set to zero
only for this individual witness, not in the common specialization. -/
theorem cross_certificate (g h : G) (hne : g≠h)
    (hc : CrossSpan I (B g) (C h) (R g) (R h)) :
    ∃ Q : MvPolynomial (Param G I S B C R) ℂ,Q≠0 ∧
      ∀ p, eval p Q≠0 → Function.Surjective
        (crossMatrix (px p g) (py p g) (px p h)
          (fun t k => pz p h t (.inl k))).mulVec := by
  classical
  let P := Param G I S B C R
  let xp (t : R g) (i : I) : MvPolynomial P ℂ := X ⟨g,(t,.inl i)⟩
  let yp (t : R g) (j : B g) : MvPolynomial P ℂ := X ⟨g,(t,.inr (.inl j))⟩
  let xp' (t : R h) (i : I) : MvPolynomial P ℂ := X ⟨h,(t,.inl i)⟩
  let zp (t : R h) (k : C h) : MvPolynomial P ℂ :=
    X ⟨h,(t,.inr (.inr (.inl k)))⟩
  let N := crossMatrix xp yp xp' zp
  obtain ⟨x,y,x',z,hs⟩ := hc
  let a : Col I (B g) (C g ⊕ S) (R g) → ℂ :=
    pack x y (fun _ _ => 0)
  let b : Col I (B h) (C h ⊕ S) (R h) → ℂ :=
    pack x' (fun _ _ => 0) (fun t => Sum.elim (z t) (fun _ => 0))
  let p : P → ℂ := fun q => fiber g a q+fiber h b q
  have hx : (fun t i => eval p (xp t i))=x := by
    funext t i
    simp [xp,p,a,fiber_same,fiber_other,hne,pack]
  have hy : (fun t j => eval p (yp t j))=y := by
    funext t j
    simp [yp,p,a,fiber_same,fiber_other,hne,pack]
  have hx' : (fun t i => eval p (xp' t i))=x' := by
    funext t i
    simp [xp',p,b,fiber_same,fiber_other,Ne.symm hne,pack]
  have hz : (fun t k => eval p (zp t k))=z := by
    funext t k
    simp [zp,p,b,fiber_same,fiber_other,Ne.symm hne,pack]
  have hsur : Function.Surjective (N.map (eval p)).mulVec := by
    change Function.Surjective ((crossMatrix xp yp xp' zp).map (eval p)).mulVec
    rw [eval_cross,hx,hy,hx',hz]
    exact hs
  obtain ⟨Q,hQ,hcert⟩ := CommonBorderGlue.surjectivity_polynomial N p hsur
  refine ⟨Q,hQ,?_⟩
  intro p' hp'
  have H := hcert p' hp'
  change Function.Surjective ((crossMatrix xp yp xp' zp).map (eval p')).mulVec at H
  rw [eval_cross] at H
  change Function.Surjective
    (crossMatrix (fun t i => p' ⟨g,(t,.inl i)⟩)
      (fun t j => p' ⟨g,(t,.inr (.inl j))⟩)
      (fun t i => p' ⟨h,(t,.inl i)⟩)
      (fun t k => p' ⟨h,(t,.inr (.inr (.inl k)))⟩)).mulVec
  simpa only [xp,yp,xp',zp,eval_X] using H

end Witnesses

section Assembly
variable {G I S : Type} {B C R : G → Type}
  [Fintype G] [Fintype I] [Fintype S] [DecidableEq G]
  [∀ g, Fintype (B g)] [∀ g, Fintype (C g)] [∀ g, Fintype (R g)]
  [∀ g, DecidableEq (B g)] [∀ g, DecidableEq (C g)]

/-- Exactly the original simultaneous minor argument. The diagonal
and cross witnesses may be different, but all final factors agree
on the one common specialization. -/
theorem common_tuple
    (hd : ∀ g,ActualSpan I (B g) (C g ⊕ S) (R g))
    (hc : ∀ g h,g≠h → CrossSpan I (B g) (C h) (R g) (R h)) :
    ∃ p : Param G I S B C R → ℂ,
      (∀ g,At (fun _ : R g => true) (px p g) (py p g) (pz p g)) ∧
      (∀ g h,g≠h → Function.Surjective
        (crossMatrix (px p g) (py p g) (px p h)
          (fun t k => pz p h t (.inl k))).mulVec) := by
  classical
  let P := Param G I S B C R
  have hD (g : G) : ∃ Q : MvPolynomial P ℂ,Q≠0 ∧
      ∀ p,eval p Q≠0 → At (fun _ : R g => true) (px p g) (py p g) (pz p g) :=
    diagonal_certificate g (hd g)
  have hC (g h : G) : ∃ Q : MvPolynomial P ℂ,Q≠0 ∧
      ∀ p,eval p Q≠0 → g≠h → Function.Surjective
        (crossMatrix (px p g) (py p g) (px p h)
          (fun t k => pz p h t (.inl k))).mulVec := by
    by_cases he : g=h
    · exact ⟨1,one_ne_zero,fun _ _ hn => (hn he).elim⟩
    · obtain ⟨Q,hQ,hcert⟩ := cross_certificate (S:=S) g h he (hc g h he)
      exact ⟨Q,hQ,fun p hp _ => hcert p hp⟩
  choose Q hQ hdiag using hD
  choose W hW hcross using hC
  let L := (∏ g : G,Q g)*(∏ g : G,∏ h : G,W g h)
  have hL : L≠0 := by
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun g _ => hQ g)
    · apply Finset.prod_ne_zero_iff.mpr
      intro g _
      exact Finset.prod_ne_zero_iff.mpr (fun h _ => hW g h)
  have hex : ∃ p : P → ℂ,eval p L≠0 := by
    by_contra! h
    apply hL
    apply MvPolynomial.funext
    intro p
    rw [h p,map_zero]
  obtain ⟨p,hp⟩ := hex
  change eval p ((∏ g : G,Q g)*(∏ g : G,∏ h : G,W g h))≠0 at hp
  simp only [map_mul,map_prod] at hp
  obtain ⟨hqd,hwd⟩ := mul_ne_zero_iff.mp hp
  refine ⟨p,?_,?_⟩
  · intro g
    exact hdiag g p ((Finset.prod_ne_zero_iff.mp hqd) g (Finset.mem_univ g))
  · intro g h hne
    have hg := (Finset.prod_ne_zero_iff.mp hwd) g (Finset.mem_univ g)
    exact hcross g h p ((Finset.prod_ne_zero_iff.mp hg) h (Finset.mem_univ h)) hne

/-- Shared-column block amplification of the original paper, with
only its original local diagonal and cross hypotheses. -/
theorem amplify
    (hd : ∀ g,ActualSpan I (B g) (C g ⊕ S) (R g))
    (hc : ∀ g h,g≠h → CrossSpan I (B g) (C h) (R g) (R h)) :
    ActualSpan I (Sigma B) (Sigma C ⊕ S) (Sigma R) := by
  obtain ⟨p,hD,hC⟩ := common_tuple hd hc
  exact glue_at (px p) (py p) (pz p) hD hC

end Assembly

#print axioms diagonal_certificate
#print axioms cross_certificate
#print axioms common_tuple
#print axioms amplify
end ResearchVerification.Friedland.RectH2.SharedColumnOpen
