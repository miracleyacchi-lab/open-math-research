import NodalGeneric

/-! An exact linear system exhibiting independence of the common pencils.
The entries depend polynomially on the marked first factors. -/
namespace RectangularH3.Packing
open MvPolynomial Nodal
noncomputable section

variable {R B T : Type*} {n q : ℕ} [Fintype T] [DecidableEq T]

abbrev PCol (q : ℕ) := Option (Fin q)

def lamP (j : Fin q) : ℂ := ((j.val + 1 : ℕ) : ℂ)

def PencilIndependent (s : T → R) (x : R → Fin (n+3) → ℂ) (q : ℕ) : Prop :=
  ∀ w : T → PCol q → ℂ, (∀ j, ∑ t, w t j = 0) →
    (∀ t (j : Fin q), (x (s t) 0 + lamP j * x (s t) 1) * w t (some j) +
      x (s t) 2 * w t none = 0) → ∀ t j, w t j = 0

def pencilTest (s : T → R) (q : ℕ) :
    Matrix (PCol q ⊕ (T × Fin q)) (T × PCol q) (MvPolynomial (Vars (Fin (n+3)) B R) ℂ) :=
  fun v (u,j) => match v with
    | .inl k => if j = k then 1 else 0
    | .inr (t,k) => if t = u then
        (if j = some k then X (s t,.inl 0) + C (lamP k) * X (s t,.inl 1) else 0) +
        (if j = none then X (s t,.inl 2) else 0)
      else 0

theorem pencilTest_kernel (s : T → R) (z : Vars (Fin (n+3)) B R → ℂ)
    (w : T × PCol q → ℂ) :
    ((pencilTest s q).map (eval z)).mulVec w = 0 ↔
      (∀ j, ∑ t, w (t,j) = 0) ∧
      (∀ t (j : Fin q), (z (s t,.inl 0)+lamP j*z (s t,.inl 1))*w (t,some j) +
        z (s t,.inl 2)*w (t,none) = 0) := by
  have hm (j : PCol q) :
      ((pencilTest s q).map (eval z)).mulVec w (.inl j) = ∑ t, w (t,j) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,pencilTest,apply_ite,ite_mul]
  have ht (t : T) (j : Fin q) :
      ((pencilTest s q).map (eval z)).mulVec w (.inr (t,j)) =
        (z (s t,.inl 0)+lamP j*z (s t,.inl 1))*w (t,some j) +
          z (s t,.inl 2)*w (t,none) := by
    change (∑ r : T × PCol q, eval z (pencilTest s q (.inr (t,j)) r)*w r) = _
    rw [Fintype.sum_prod_type,Finset.sum_eq_single t]
    · have he (u : PCol q) :
        eval z (pencilTest s q (.inr (t,j)) (t,u))*w (t,u) =
        (if u = some j then (z (s t,.inl 0)+lamP j*z (s t,.inl 1))*w (t,u) else 0) +
          (if u = none then z (s t,.inl 2)*w (t,u) else 0) := by
        by_cases h1 : u = some j <;> by_cases h2 : u = none <;>
          simp [pencilTest,h1,h2,add_mul]
      simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    · intro u _ hu
      simp only [pencilTest,if_neg hu.symm,map_zero,zero_mul,Finset.sum_const_zero]
    · simp
  constructor
  · intro h
    exact ⟨fun j => (hm j).symm.trans (congrFun h _),
      fun t j => (ht t j).symm.trans (congrFun h _)⟩
  · rintro ⟨h,g⟩
    funext v
    rcases v with j|⟨t,j⟩
    · exact (hm j).trans (h j)
    · exact (ht t j).trans (g t j)

theorem pencilTest_iff (s : T → R) (z : Vars (Fin (n+3)) B R → ℂ) :
    Function.Injective ((pencilTest s q).map (eval z)).mulVec ↔
      PencilIndependent s (fun p i => z (p,.inl i)) q := by
  constructor
  · intro h w hw hq t j
    have he := (pencilTest_kernel s z (fun (t,j) => w t j)).mpr ⟨hw,hq⟩
    exact congrFun (h (he.trans (Matrix.mulVec_zero _).symm)) (t,j)
  · intro h u v huv
    have he : ((pencilTest s q).map (eval z)).mulVec (u-v) = 0 := by
      rw [Matrix.mulVec_sub,huv,sub_self]
    obtain ⟨hF,hs⟩ := (pencilTest_kernel s z _).mp he
    apply sub_eq_zero.mp
    funext ⟨t,j⟩
    exact h _ hF hs t j

theorem pencil_generic (s : T → R)
    (h : ∃ x : R → Fin (n+3) → ℂ, PencilIndependent s x q) :
    Contact.Generic (fun z : Vars (Fin (n+3)) B R → ℂ =>
      PencilIndependent s (fun p i => z (p,.inl i)) q) := by
  simp_rw [← pencilTest_iff]
  apply Contact.generic_injective
  obtain ⟨x,hx⟩ := h
  refine ⟨fun (p,t) => t.elim (x p) (fun _ => 0),?_⟩
  rw [pencilTest_iff]
  exact hx

end
#print axioms pencil_generic
end RectangularH3.Packing
