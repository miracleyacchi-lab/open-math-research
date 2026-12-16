import NormalSum
import GaleCells

/-! Any number of receiver groups with one common pivot. This is
the arbitrary-arity form of the checked DoubleGale calculation. -/
namespace RectangularH3.AxisGraph.Pivot
open Gale Nodal
noncomputable section

variable {A B R S : Type} [Fintype A] [Fintype B] [Fintype S] {m : ℕ}
variable [DecidableEq A] [DecidableEq B]
abbrev Fan (m : ℕ) (S : Type*) := (Fin m × S) ⊕ Unit

def tag (s : Fin m → S → R) (p : R) : Fan m S → R
  | .inl (i,t) => s i t
  | .inr _ => p

def charge (i : Fin m) : Fan m S → ℂ
  | .inl (j,_) => if j=i then 1 else 0
  | .inr _ => 1

theorem charge_sum (i : Fin m) (F : Fan m S → ℂ) :
    ∑ t, charge i t * F t = (∑ t, F (.inl (i,t))) + F (.inr ()) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [charge]
    · intro j _ hj; simp [charge,hj]
    · simp
  · simp [charge]

variable {z : Vars A B R → ℂ} {s : Fin m → S → R} {p : R}


theorem fan_kernel (h : GaleDirect (tag s p) charge (Xat z) (Yat z))
    (F : Forms A B) (hP : F ∈ normal z p) (hS : ∀ i, F ∈ normalSum z (s i)) :
    F=0 := by
  have hex (i : Fin m) : ∃ u : NormalList z (s i), sumNormals z (s i) u = F := hS i
  choose u hu using hex
  let G : Fan m S → B → A → ℂ
    | .inl (i,t) => fun j a => -((u i t).val (j,a))
    | .inr _ => fun j a => F (j,a)
  have hn (i : Fin m) (t : S) : -((u i t).val) ∈ normal z (s i t) :=
    (normal z _).neg_mem (u i t).property
  have hG (q : Fan m S) : Ann (Xat z) (Yat z) (tag s p q) (G q) := by
    rcases q with ⟨i,t⟩|⟨⟩
    · change Ann (Xat z) (Yat z) (s i t) (fun j a => -((u i t).val (j,a)))
      exact (normal_iff z (s i t) (-(u i t).val)).mp (hn i t)
    · exact (normal_iff z _ _).mp hP
  have hs (i : Fin m) (j : B) (a : A) : ∑ t, charge i t * G t j a = 0 := by
    rw [charge_sum]
    have he : (∑ t, (u i t).val (j,a)) = F (j,a) := by
      simpa only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply] using
        congrFun (hu i) (j,a)
    change (∑ t, -((u i t).val (j,a))) + F (j,a) = 0
    rw [Finset.sum_neg_distrib,he,neg_add_cancel]
  funext ⟨j,a⟩
  exact congrFun (congrFun (h G hG hs (.inr ())) j) a


theorem fan_of_kernel (hd : ∀ i, Direct (s i) (Xat z) (Yat z))
    (hp : ∀ F ∈ normal z p, (∀ i, F ∈ normalSum z (s i)) → F=0) :
    GaleDirect (tag s p) charge (Xat z) (Yat z) := by
  intro F hF hS q
  let v : Forms A B := fun (j,a) => F (.inr ()) j a
  let u (i : Fin m) : NormalList z (s i) := fun t =>
    ⟨fun (j,a) => F (.inl (i,t)) j a,(normal_iff z _ _).mpr (hF (.inl (i,t)))⟩
  have hN : v ∈ normal z p := (normal_iff z _ _).mpr (hF (.inr ()))
  have hsum (i : Fin m) : sumNormals z (s i) (u i) + v = 0 := by
    funext ⟨j,a⟩
    have h := hS i j a
    rw [charge_sum] at h
    simpa only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
      Pi.add_apply,Pi.zero_apply,u,v] using h

  have hv : v = 0 := by
    apply hp v hN
    intro i
    refine ⟨-u i,?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hsum i)).symm
  rcases q with ⟨i,t⟩|⟨⟩
  · apply hd i (fun t => F (.inl (i,t))) (fun t => hF (.inl (i,t))) _ t
    intro j a
    have h := congrFun (hsum i) (j,a)
    rw [hv,add_zero] at h
    simpa only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
      Pi.add_apply,Pi.zero_apply,u,v] using h
  · funext j a; exact congrFun hv (j,a)


#print axioms fan_kernel
#print axioms fan_of_kernel
end
end RectangularH3.AxisGraph.Pivot
