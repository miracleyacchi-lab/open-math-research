import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Two moments on every antidiagonal detect every rank-two form

This is the structural part of the explicit CROSS_LIFTS probe. The
antidiagonal identities, rather than a generic matrix assumption, force
a nonzero form with a least antidiagonal to have a nonzero literal 3×3
minor. This contradicts being a difference of two product forms.
-/
namespace RectangularH3.Contact
open scoped BigOperators

def diagIndex {a b : ℕ} (p : Fin a × Fin b) : ℕ := p.1.val + p.2.val

theorem sortedTriple {A : Type*} [LinearOrder A] {x y z : A}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
    (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by
  rcases lt_or_gt_of_ne hxy with h|h
  · rcases lt_or_gt_of_ne hyz with k|k
    · exact Or.inl ⟨h,k⟩
    · rcases lt_or_gt_of_ne hxz with l|l
      · exact Or.inr (Or.inl ⟨l,k⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l,h⟩))))
  · rcases lt_or_gt_of_ne hxz with k|k
    · exact Or.inr (Or.inr (Or.inl ⟨h,k⟩))
    · rcases lt_or_gt_of_ne hyz with l|l
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l,k⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l,h⟩))))

theorem least_support_triple {K : Type*} [Field K] {a b : ℕ}
    (w : Fin a → K) (hw : Function.Injective w) (M : Fin a × Fin b → K) (d : ℕ)
    (hne : ∃ p, diagIndex p = d ∧ M p ≠ 0)
    (hS : (∑ p, if diagIndex p = d then M p else 0) = 0)
    (hW : (∑ p, if diagIndex p = d then w p.1 * M p else 0) = 0) :
    ∃ p q r : Fin a × Fin b, p.1 < q.1 ∧ q.1 < r.1 ∧
      diagIndex p = d ∧ diagIndex q = d ∧ diagIndex r = d ∧
      M p ≠ 0 ∧ M q ≠ 0 ∧ M r ≠ 0 := by
  classical
  let s : Finset (Fin a × Fin b) := Finset.univ.filter (fun p => diagIndex p = d ∧ M p ≠ 0)
  have memS (p : Fin a × Fin b) : p ∈ s ↔ diagIndex p = d ∧ M p ≠ 0 := by simp [s]
  have hs : ∑ p ∈ s, M p = 0 := by
    calc
      ∑ p ∈ s, M p = ∑ p, if diagIndex p=d then M p else 0 := by
        rw [show s = _ from rfl,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : diagIndex p=d <;> by_cases hm : M p=0 <;> simp [h,hm]
      _ = 0 := hS
  have hws : ∑ p ∈ s, w p.1*M p = 0 := by
    calc
      ∑ p ∈ s, w p.1*M p = ∑ p, if diagIndex p=d then w p.1*M p else 0 := by
        rw [show s = _ from rfl,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : diagIndex p=d <;> by_cases hm : M p=0 <;> simp [h,hm]
      _ = 0 := hW
  have rowInj {p q : Fin a × Fin b} (hp : p ∈ s) (hq : q ∈ s) (he : p.1=q.1) : p=q := by
    have h₁ := (memS _).mp hp
    have h₂ := (memS _).mp hq
    have hv := congrArg Fin.val he
    unfold diagIndex at h₁ h₂
    exact Prod.ext he (Fin.ext (by omega))
  have hc₀ : 0 < s.card := by
    obtain ⟨p,hp⟩ := hne
    exact Finset.card_pos.mpr ⟨p,(memS _).mpr hp⟩
  have hc : 2 < s.card := by
    by_contra! hl
    obtain eq|eq : s.card=1 ∨ s.card=2 := by omega
    · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp eq
      have hpn := ((memS p).mp (by simp [hp])).2
      exact hpn (by simpa [hp] using hs)
    · obtain ⟨p,q,hne,hpq⟩ := Finset.card_eq_two.mp eq
      have hpn := ((memS p).mp (by simp [hpq])).2
      have hne' : w p.1 ≠ w q.1 := fun h => hne (rowInj (by simp [hpq]) (by simp [hpq]) (hw h))
      have ht : M p + M q = 0 := by simpa [hpq,hne] using hs
      have hu : w p.1*M p + w q.1*M q = 0 := by simpa [hpq,hne] using hws
      have hzero : (w p.1-w q.1)*M p = 0 := by
        calc
          (w p.1-w q.1)*M p = (w p.1*M p+w q.1*M q)-w q.1*(M p+M q) := by ring
          _ = 0 := by rw [hu,ht,mul_zero,sub_zero]
      exact (mul_ne_zero (sub_ne_zero.mpr hne') hpn) hzero
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card_iff.mp hc
  have mk (u v w : Fin a × Fin b) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
      (huv : u.1<v.1) (hvw : v.1<w.1) :
      ∃ p q r : Fin a × Fin b, p.1 < q.1 ∧ q.1 < r.1 ∧
        diagIndex p = d ∧ diagIndex q = d ∧ diagIndex r = d ∧ M p ≠ 0 ∧ M q ≠ 0 ∧ M r ≠ 0 :=
    ⟨u,v,w,huv,hvw,((memS _).mp hu).1,((memS _).mp hv).1,((memS _).mp hw).1,
      ((memS _).mp hu).2,((memS _).mp hv).2,((memS _).mp hw).2⟩
  rcases sortedTriple (fun h=> hpq (rowInj hp hq h)) (fun h=> hpr (rowInj hp hr h))
    (fun h=> hqr (rowInj hq hr h)) with h|h|h|h|h|h
  · exact mk p q r hp hq hr h.1 h.2
  · exact mk p r q hp hr hq h.1 h.2
  · exact mk q p r hq hp hr h.1 h.2
  · exact mk q r p hq hr hp h.1 h.2
  · exact mk r p q hr hp hq h.1 h.2
  · exact mk r q p hr hq hp h.1 h.2

def selectedMinor {K : Type*} [Field K] {a b : ℕ}
    (M : Fin a × Fin b → K) (p q r : Fin a × Fin b) : Matrix (Fin 3) (Fin 3) K :=
  !![M p, M (p.1,q.2), M (p.1,r.2);
     M (q.1,p.2), M q, M (q.1,r.2);
     M (r.1,p.2), M (r.1,q.2), M r]

/-- In the least nonzero diagonal the three chosen columns are in
descending order. The cells strictly above the chosen diagonal vanish.
Only these minors are needed; no matrix rank computation is performed. -/
theorem zero_of_moments_of_minors {K : Type*} [Field K] {a b : ℕ}
    (w : Fin a → K) (hw : Function.Injective w) (M : Fin a × Fin b → K)
    (hS : ∀ d : ℕ, (∑ p, if diagIndex p=d then M p else 0) = 0)
    (hW : ∀ d : ℕ, (∑ p, if diagIndex p=d then w p.1*M p else 0)=0)
    (hm : ∀ p q r, (selectedMinor M p q r).det=0) :
    ∀ p, M p = 0 := by
  classical
  by_contra! hf
  obtain ⟨v,hv⟩ := hf
  let P := fun d => ∃ p, diagIndex p=d ∧ M p≠0
  have hex : ∃ d, P d := ⟨diagIndex v,v,rfl,hv⟩
  let d := Nat.find hex
  obtain ⟨p,q,r,hpq,hqr,hp,hq,hr,hnp,hnq,hnr⟩ :=
    least_support_triple w hw M d (Nat.find_spec hex) (hS d) (hW d)
  have hzero (p : Fin a × Fin b) (hp : diagIndex p<d) : M p=0 := by
    by_contra hne
    exact (Nat.find_min' hex ⟨p,rfl,hne⟩).not_gt hp
  have z01 : M (p.1,q.2)=0 := hzero _ (by simp [diagIndex] at *; omega)
  have z02 : M (p.1,r.2)=0 := hzero _ (by simp [diagIndex] at *; omega)
  have z12 : M (q.1,r.2)=0 := hzero _ (by simp [diagIndex] at *; omega)
  have hn : (selectedMinor M p q r).det=M p*M q*M r := by
    rw [Matrix.det_fin_three]
    simp [selectedMinor,z01,z02,z12]
  exact (mul_ne_zero (mul_ne_zero hnp hnq) hnr) (hn ▸ hm p q r)

theorem rank_two_detected_by_moments {K : Type*} [Field K] {a b : ℕ}
    (w : Fin a → K) (hw : Function.Injective w)
    (x x' : Fin a → K) (y y' : Fin b → K)
    (hS : ∀ d : ℕ, (∑ p : Fin a × Fin b,
       if diagIndex p=d then x p.1*y p.2-x' p.1*y' p.2 else 0) = 0)
    (hW : ∀ d : ℕ, (∑ p : Fin a × Fin b,
       if diagIndex p=d then w p.1*(x p.1*y p.2-x' p.1*y' p.2) else 0)=0) :
    ∀ p : Fin a × Fin b, x p.1*y p.2=x' p.1*y' p.2 := by
  let M : Fin a × Fin b → K := fun p => x p.1*y p.2-x' p.1*y' p.2
  have hm (p q r : Fin a × Fin b) : (selectedMinor M p q r).det=0 := by
    rw [Matrix.det_fin_three]
    simp [selectedMinor,M]
    ring
  intro p
  exact sub_eq_zero.mp (zero_of_moments_of_minors w hw M hS hW hm p)

#print axioms zero_of_moments_of_minors
#print axioms rank_two_detected_by_moments
end RectangularH3.Contact
