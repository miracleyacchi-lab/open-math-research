import NormalSum
import OverlapWitness

/-! Two independent receiver incidences with one common form at the
pivot. Their literal equation matrix is injective exactly when both
receiver tests are direct and their pivot intersections are disjoint. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {A B R S : Type*} [Fintype A] [Fintype B] [Fintype S]
variable [DecidableEq A] [DecidableEq B]

abbrev Double (S : Type*) := (Fin 2 × S) ⊕ Unit

def doubleTag (s : Fin 2 → S → R) (p : R) : Double S → R
  | .inl (i,t) => s i t
  | .inr _ => p

def doubleWeight (i : Fin 2) : Double S → ℂ
  | .inl (j,_) => if j=i then 1 else 0
  | .inr _ => 1

theorem double_sum (i : Fin 2) (F : Double S → ℂ) :
    ∑ t, doubleWeight i t * F t = (∑ t, F (.inl (i,t))) + F (.inr ()) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [doubleWeight]
    · intro j _ hj; simp [doubleWeight,hj]
    · simp
  · simp [doubleWeight]

variable {z : Vars A B R → ℂ} {s : Fin 2 → S → R} {p : R}

omit [DecidableEq A] [DecidableEq B] in
theorem double_direct (h : GaleDirect (doubleTag s p) doubleWeight (Xat z) (Yat z)) (i : Fin 2) :
    Direct (s i) (Xat z) (Yat z) := by
  intro F hF hS t
  let G : Double S → B → A → ℂ
    | .inl (j,v) => if j=i then F v else 0
    | .inr _ => 0
  have hG (q : Double S) : Ann (Xat z) (Yat z) (doubleTag s p q) (G q) := by
    rcases q with ⟨j,v⟩|⟨⟩
    · by_cases hj : j=i
      · subst j; simpa [G,doubleTag] using hF v
      · simpa [G,doubleTag,hj] using ann_zero (Xat z) (Yat z) (s j v)
    · exact ann_zero (Xat z) (Yat z) p
  have hs (k : Fin 2) (j : B) (a : A) : ∑ q, doubleWeight k q * G q j a = 0 := by
    rw [double_sum]
    by_cases hk : k=i
    · subst k; simpa [G] using hS j a
    · simp [G,hk]
  simpa [G] using h G hG hs (.inl (i,t))

def pivotLine (z : Vars A B R → ℂ) (p : R) (s : S → R) : Submodule ℂ (Forms A B) :=
  normal z p ⊓ normalSum z s

set_option maxHeartbeats 750000 in
theorem disjoint_of_double (h : GaleDirect (doubleTag s p) doubleWeight (Xat z) (Yat z)) :
    Disjoint (pivotLine z p (s 0)) (pivotLine z p (s 1)) := by
  rw [Submodule.disjoint_def]
  intro F h₀ h₁
  have hex (i : Fin 2) : ∃ u : NormalList z (s i), sumNormals z (s i) u = F := by
    fin_cases i
    · exact h₀.2
    · exact h₁.2
  choose u hu using hex
  let G : Double S → B → A → ℂ
    | .inl (i,t) => fun j a => -((u i t).val (j,a))
    | .inr _ => fun j a => F (j,a)
  have hn (i : Fin 2) (t : S) : -((u i t).val) ∈ normal z (s i t) :=
    (normal z _).neg_mem (u i t).property
  have hG (q : Double S) : Ann (Xat z) (Yat z) (doubleTag s p q) (G q) := by
    rcases q with ⟨i,t⟩|⟨⟩
    · change Ann (Xat z) (Yat z) (s i t) (fun j a => -((u i t).val (j,a)))
      exact (normal_iff z (s i t) (-(u i t).val)).mp (hn i t)
    · exact (normal_iff z _ _).mp h₀.1
  have hs (i : Fin 2) (j : B) (a : A) : ∑ t, doubleWeight i t * G t j a = 0 := by
    rw [double_sum]
    have he : (∑ t, (u i t).val (j,a)) = F (j,a) := by
      simpa only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply] using
        congrFun (hu i) (j,a)
    change (∑ t, -((u i t).val (j,a))) + F (j,a) = 0
    rw [Finset.sum_neg_distrib,he,neg_add_cancel]
  funext ⟨j,a⟩
  exact congrFun (congrFun (h G hG hs (.inr ())) j) a

theorem double_of_disjoint (hd : ∀ i, Direct (s i) (Xat z) (Yat z))
    (hp : Disjoint (pivotLine z p (s 0)) (pivotLine z p (s 1))) :
    GaleDirect (doubleTag s p) doubleWeight (Xat z) (Yat z) := by
  intro F hF hS q
  let v : Forms A B := fun (j,a) => F (.inr ()) j a
  let u (i : Fin 2) : NormalList z (s i) := fun t =>
    ⟨fun (j,a) => F (.inl (i,t)) j a,(normal_iff z _ _).mpr (hF (.inl (i,t)))⟩
  have hN : v ∈ normal z p := (normal_iff z _ _).mpr (hF (.inr ()))
  have hsum (i : Fin 2) : sumNormals z (s i) (u i) + v = 0 := by
    funext ⟨j,a⟩
    have h := hS i j a
    rw [double_sum] at h
    simpa only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
      Pi.add_apply,Pi.zero_apply,u,v] using h
  have hL (i : Fin 2) : v ∈ pivotLine z p (s i) := by
    refine ⟨hN,⟨-u i,?_⟩⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hsum i)).symm
  have hv := Submodule.disjoint_def.mp hp v (hL 0) (hL 1)
  rcases q with ⟨i,t⟩|⟨⟩
  · apply hd i (fun t => F (.inl (i,t))) (fun t => hF (.inl (i,t))) _ t
    intro j a
    have h := congrFun (hsum i) (j,a)
    rw [hv,add_zero] at h
    simpa only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
      Pi.add_apply,Pi.zero_apply,u,v] using h
  · funext j a; exact congrFun hv (j,a)

#print axioms disjoint_of_double
#print axioms double_of_disjoint
end
end RectangularH3.Gale
