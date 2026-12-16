import PacketCondition
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Preservation of the successor hypothesis through a donor step

Work in the **actual entire affine fibre** Y₀ + H U of the full projection.
For the current receiver, Q is complementary enough on U that this
fibre maps onto the full projected matrix space. The raw rank chart is
nonempty at H = 0. The new receiver rank and successor charts are nonempty
by surjectivity. Their common point thus has all three properties.
-/
namespace RectangularH3.Packet

open Matrix MvPolynomial

noncomputable section

theorem Chart.pull {σ τ : Type*} {A : (σ → ℂ) → Prop} (h : Chart A)
    (g : σ → MvPolynomial τ ℂ)
    (f : (τ → ℂ) → (σ → ℂ))
    (he : ∀ t i, eval t (g i) = f t i)
    (hs : Function.Surjective f) : Chart (fun t => A (f t)) := by
  obtain ⟨P,hP,ha⟩ := h
  have heval (t : τ → ℂ) : eval t (bind₁ g P) = eval (f t) P := by
    have hv : (fun i => eval t (g i)) = f t := funext (he t)
    rw [← hv]
    exact eval₂Hom_bind₁ (RingHom.id ℂ) t g P
  have hn : bind₁ g P ≠ 0 := by
    obtain ⟨x,hx⟩ := Chart.ex (A := fun x => eval x P ≠ 0)
      ⟨P,hP,fun _ hx => hx⟩
    obtain ⟨t,rfl⟩ := hs x
    rw [← heval] at hx
    intro hz
    exact hx (by rw [hz,map_zero])
  exact ⟨_,hn,fun t ht => ha _ (by rwa [← heval])⟩

variable {b m s k kf : ℕ}

def farRank (Y : Matrix (Fin m) (Fin k) ℂ) : Prop :=
  k ≤ m → ∃ L : Matrix (Fin k) (Fin m) ℂ, L * Y = 1

theorem far_chart (m k : ℕ) : Chart (fun y : SlotsVar m k → ℂ => farRank (middleMatrix y)) := by
  by_cases h : k ≤ m
  · let T : Matrix (Fin k) (Fin m) (MvPolynomial (SlotsVar m k) ℂ) :=
      Matrix.of (fun j i => X (i,j))
    let y₀ : SlotsVar m k → ℂ := fun ij => if Fin.castLE h ij.2 = ij.1 then 1 else 0
    have ht : Function.Surjective (T.map (eval y₀)).mulVec := by
      intro v
      obtain ⟨w,hw⟩ := (Fin.castLE_injective h).surjective_comp_right v
      refine ⟨w,?_⟩
      funext i
      simp [mulVec_apply_eq_sum,T,y₀,ite_mul]
      exact congrFun hw i
    refine (chart_surjective T y₀ ht).mono fun y hy _ => ?_
    apply Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    have he : (T.map (eval y)) = (middleMatrix y).transpose := by
      ext; simp [T,middleMatrix]
    rw [he] at hy
    simpa only [Function.Surjective,Matrix.mulVec_transpose] using hy
  exact ⟨1,one_ne_zero,fun _ _ hw => (h hw).elim⟩

abbrev Par (m s : ℕ) := MvPolynomial (SlotsVar m s) ℂ

def freeVars (m s : ℕ) : Matrix (Fin m) (Fin s) (Par m s) :=
  Matrix.of (fun i j => X (i,j))

def fibre (Y₀ : Matrix (Fin m) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ) :
    Matrix (Fin m) (Fin b) (Par m s) :=
  Y₀.map C + freeVars m s * U.map C

def atFibre (Y₀ : Matrix (Fin m) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ)
    (t : SlotsVar m s → ℂ) : Matrix (Fin m) (Fin b) ℂ := Y₀ + middleMatrix t * U

theorem eval_fibre (Y₀ : Matrix (Fin m) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ)
    (t : SlotsVar m s → ℂ) :
    (fibre Y₀ U).map (eval t) = atFibre Y₀ U t := by
  have hu : (U.map (C : ℂ →+* Par m s)).map (eval t) = U := by ext; simp
  have hy : (Y₀.map (C : ℂ →+* Par m s)).map (eval t) = Y₀ := by ext; simp
  have hv : (freeVars m s).map (eval t) = middleMatrix t := by
    ext; simp [freeVars,middleMatrix]
  unfold fibre atFibre
  rw [Matrix.map_add,Matrix.map_mul,hu,hy,hv]
  exact fun _ _ => map_add _ _ _

theorem raw_chart (Y₀ : Matrix (Fin m) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ)
    (h₀ : Function.Surjective Y₀.mulVec) :
    Chart (fun t => Function.Surjective (atFibre Y₀ U t).mulVec) := by
  have hzero : middleMatrix (m := m) (k := s) 0 = 0 := rfl
  have hw : Function.Surjective ((fibre Y₀ U).map (eval 0)).mulVec := by
    rw [eval_fibre,atFibre,hzero,Matrix.zero_mul,add_zero]
    exact h₀
  exact (chart_surjective (fibre Y₀ U) 0 hw).mono fun t ht => by rwa [eval_fibre] at ht

theorem pull_projected (Y₀ : Matrix (Fin m) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ)
    (Q : Matrix (Fin b) (Fin k) ℂ)
    (hq : ∃ L : Matrix (Fin k) (Fin s) ℂ, L * (U * Q) = 1)
    {A : Matrix (Fin m) (Fin k) ℂ → Prop}
    (h : Chart (fun y : SlotsVar m k → ℂ => A (middleMatrix y))) :
    Chart (fun t => A (atFibre Y₀ U t * Q)) := by
  obtain ⟨L,hL⟩ := hq
  let g : SlotsVar m k → Par m s := fun ij => (fibre Y₀ U * Q.map (C : ℂ →+* Par m s)) ij.1 ij.2
  let f : (SlotsVar m s → ℂ) → SlotsVar m k → ℂ :=
    fun t ij => (atFibre Y₀ U t * Q) ij.1 ij.2
  have he (t : SlotsVar m s → ℂ) (i : SlotsVar m k) : eval t (g i) = f t i := by
    change ((fibre Y₀ U * Q.map (C : ℂ →+* Par m s)).map (eval t)) i.1 i.2 = _
    have hv : (Q.map (C : ℂ →+* Par m s)).map (eval t) = Q := by ext; simp
    rw [Matrix.map_mul,hv,eval_fibre]
  have hs : Function.Surjective f := by
    intro y
    let H := (middleMatrix y - Y₀ * Q) * L
    let t : SlotsVar m s → ℂ := fun ij => H ij.1 ij.2
    have hq' : atFibre Y₀ U t * Q = middleMatrix y := by
      rw [atFibre,show middleMatrix t = H from rfl, Matrix.add_mul, Matrix.mul_assoc _ U Q]
      unfold H
      rw [Matrix.mul_assoc _ L _,hL,Matrix.mul_one,add_sub_cancel]
    refine ⟨t,?_⟩
    funext i
    change (atFibre Y₀ U t * Q) i.1 i.2 = _
    rw [hq']
    rfl
  exact h.pull g f he hs

/-- The successor hypothesis is re-created at the current donor whenever
its size permits. The raw rank condition at Y₀ and every condition on Y₀ F
survive, not just the prescribed projected slot ranks. -/
theorem strong_conditioned_slots {ι : Type*} [Fintype ι] {p n : ι → ℕ}
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ) (A : ∀ i, Matrix (Fin (n i)) (Fin m) ℂ)
    (hb : ∀ i, Function.Surjective (B i).mulVec)
    (ha : ∀ i, Function.Surjective (A i).mulVec)
    (hw : ∀ i, p i + n i ≤ k)
    (Y₀ : Matrix (Fin m) (Fin b) ℂ) (h₀ : Function.Surjective Y₀.mulVec)
    (U : Matrix (Fin s) (Fin b) ℂ)
    (F : Matrix (Fin b) (Fin kf) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hf : U * F = 0) (hq : ∃ L : Matrix (Fin k) (Fin s) ℂ, L * (U * Q) = 1) :
    ∃ Y : Matrix (Fin m) (Fin b) ℂ, Y * F = Y₀ * F ∧ Function.Surjective Y.mulVec ∧
      farRank (Y * Q) ∧
      ∀ i, Function.Surjective (stackRows (B i) (A i * (Y * Q))).mulVec := by
  let S := fun Z : Matrix (Fin m) (Fin k) ℂ =>
    ∀ i, Function.Surjective (stackRows (B i) (A i * Z)).mulVec
  have hs : Chart (fun y : SlotsVar m k → ℂ => S (middleMatrix y)) :=
    Chart.all fun i => slot_chart (B i) (A i) (hb i) (ha i) (hw i)
  have hp := pull_projected Y₀ U Q hq (A := fun Z => farRank Z ∧ S Z) ((far_chart m k).pair hs)
  obtain ⟨t,hr,hf',hs'⟩ := ((raw_chart Y₀ U h₀).pair hp).ex
  refine ⟨atFibre Y₀ U t,?_,hr,hf',hs'⟩
  rw [atFibre,Matrix.add_mul,Matrix.mul_assoc _ U F,hf,Matrix.mul_zero,add_zero]

end

#print axioms strong_conditioned_slots
#print axioms Chart.pull
#print axioms far_chart
#print axioms pull_projected

end RectangularH3.Packet
