import BinFourier28
import ContactColumns

/-! The Fourier node powers may coincide. We use them only as one
specialization of the coefficient matrix. A nonempty open then permits
honest distinct, nonzero nodes, with the same test vectors. -/
namespace RectangularH3.Four.Bins
noncomputable section
open scoped BigOperators Matrix
open MvPolynomial
variable {k l m d : ℕ}

def start (m l j : ℕ) := j*m/l
def degree (m l j : ℕ) (p : Fin k) := p.val-start m l j

theorem starts_before (p : Fin k) (j : ℕ) (ht : Touch m l j p) : start m l j≤p.val := by
  obtain ⟨i,rfl⟩ := ht
  have hl : 0<l := Nat.zero_lt_of_lt i.isLt
  have hh := Nat.div_mul_le_self (pos (p,i)) m
  unfold start
  refine (Nat.div_le_div_right hh).trans ?_
  simp only [pos,Nat.mul_add_div hl,Nat.div_eq_of_lt i.isLt,add_zero,le_refl]

theorem shift (x : Cell k l) (j : ℕ) (h : Touch m l j x.1) :
    pos x=l*start m l j+l*degree m l j x.1+x.2.val := by
  rw [←Nat.mul_add]
  unfold degree
  rw [Nat.add_sub_of_le (starts_before _ _ h)]
  rfl

def Interpolates (k d : ℕ) (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) : Prop :=
  ∀ v : Cell k l → ℂ,
    (∀ j : Fin d, ∀ i, ∑ x, hit m l j.val x.1 * t i ^ degree m l j.val x.1 * z i x.2 * v x = 0) →
    v=0

theorem witness (hm : 0<m) (hl : l≤m) (hd : k*l≤d*m) :
    ∃ z : Fin m → Fin l → ℂ, ∃ t, Interpolates k d t z := by
  obtain ⟨u,hu,hr⟩ := roots m hm
  refine ⟨fun i r => u i ^ r.val,fun i => u i ^ l,?_⟩
  intro v h
  refine fourier_clear hm hl hd v u hu hr ?_
  intro j i
  have he := congrArg ((u i)^(l*start m l j.val)* ·) (h j i)
  rw [mul_zero,Finset.mul_sum] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro x _
  classical
  by_cases ht : Touch m l j.val x.1
  · rw [shift x j.val ht,pow_add,pow_add,←pow_mul]
    ring
  · simp [hit,ht]

def samples (k d : ℕ) (z : Fin m → Fin l → ℂ) :
    Matrix (Fin d × Fin m) (Cell k l) (MvPolynomial (Fin m) ℂ) := Matrix.of fun y x =>
  C (hit m l y.1.val x.1) * (X y.2) ^ degree m l y.1.val x.1 * C (z y.2 x.2)

theorem sample_eval (k d : ℕ) (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
    (v : Cell k l → ℂ) (j : Fin d) (i : Fin m) :
    ((samples k d z).map (eval t)).mulVec v (j,i) =
      ∑ x, hit m l j.val x.1 * t i ^ degree m l j.val x.1 * z i x.2 * v x := by
  simp only [Matrix.mulVec,dotProduct,samples,Matrix.map_apply,Matrix.of_apply,
    map_mul,map_pow,eval_X,eval_C]

theorem interpolation_iff (k d : ℕ) (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) :
    Interpolates k d t z ↔ Function.Injective ((samples k d z).map (eval t)).mulVec := by
  constructor
  · intro H v w hv
    apply sub_eq_zero.mp
    apply H
    intro j i
    rw [←sample_eval k d t z,Matrix.mulVec_sub,hv,sub_self,Pi.zero_apply]
  · intro H v hv
    apply H
    rw [Matrix.mulVec_zero]
    funext ⟨j,i⟩
    exact (sample_eval k d t z v j i).trans (hv j i)

theorem open_bins (hm : 0<m) (hl : l≤m) (hd : k*l≤d*m) :
    ∃ z : Fin m → Fin l → ℂ, Contact.Generic (fun t => Interpolates k d t z) := by
  obtain ⟨z,t,ht⟩ := witness hm hl hd
  refine ⟨z,(Contact.generic_injective (samples k d z) ⟨t,(interpolation_iff _ _ _ _).mp ht⟩).mono ?_⟩
  exact fun x hx => (interpolation_iff _ _ _ _).mpr hx

theorem nodes_open (m : ℕ) :
    Contact.Generic (fun t : Fin m → ℂ => Function.Injective t ∧ ∀ i, t i≠0) := by
  have hf (i : Fin m) : Contact.Generic (fun t : Fin m → ℂ => t i≠0) := by
    refine ⟨X i,X_ne_zero i,fun t ht => ?_⟩
    simpa using ht
  have hg (i j : Fin m) : Contact.Generic (fun t : Fin m → ℂ => t i=t j → i=j) := by
    by_cases h : i=j
    · exact ⟨1,one_ne_zero,fun _ _ _ => h⟩
    refine ⟨X i - X j,sub_ne_zero.mpr (X_injective.ne h),?_⟩
    intro t ht he
    simp [he] at ht
  exact ((Contact.generic_forall (fun i => Contact.generic_forall (hg i))).and
    (Contact.generic_forall hf)).mono (fun _ h => ⟨fun i j => h.1 i j,h.2⟩)

theorem interpolation (hm : 0<m) (hl : l≤m) (hd : k*l≤d*m) :
    ∃ (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ),
      Function.Injective t ∧ (∀ i, t i≠0) ∧ Interpolates k d t z := by
  obtain ⟨z,hz⟩ := open_bins hm hl hd
  obtain ⟨t,⟨hi,h₀⟩,h⟩ := ((nodes_open m).and hz).nonempty
  exact ⟨t,z,hi,h₀,h⟩

#print axioms witness
#print axioms open_bins
#print axioms interpolation
end
end RectangularH3.Four.Bins
