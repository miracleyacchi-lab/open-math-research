import PacketBinFourier
import PacketCharts
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polynomial-bin rank on the distinct-node locus

The Fourier test is a genuine specialization of the polynomial row map,
but its nodes can collide. A fixed left inverse makes injectivity an
explicit square determinant test. Intersecting with every nonzero node
and pairwise difference restores distinct nodes before interpolation.
-/
namespace RectangularH3.Packet.Bin
open Matrix MvPolynomial

noncomputable section

variable {m e N n : ℕ}

def evalMatrix (N e n : ℕ) (t z : Fin m → ℂ) :
    Matrix (Fin n × Fin m) (Fin N) ℂ :=
  Matrix.of (fun x q => row m e x.1.val q.val (t x.2) (z x.2))

theorem witness {z : Fin m → ℂ} (hm : 0<m) (he : 0<e) (hle : e≤m)
    (hi : Function.Injective z) (hz : ∀ i, (z i)^m=1) (hn : N≤n*m) :
    Function.Injective (evalMatrix N e n (fun i => (z i)^e) z).mulVec := by
  let A := evalMatrix N e n (fun i => (z i)^e) z
  change Function.Injective A.mulVecLin
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let X : ℕ → ℂ := fun q => if h : q<N then x ⟨q,h⟩ else 0
  have hs (b : Fin n) (i : Fin m) :
      ∑ q ∈ Finset.range N, row m e b.val q ((z i)^e) (z i) * X q = 0 := by
    have h := congrFun hx (b,i)
    change (∑ q : Fin N, row m e b.val q.val ((z i)^e) (z i) * x q) = 0 at h
    rw [← h]
    exact (Fin.sum_univ_eq_sum_range
      (fun q => row m e b.val q ((z i)^e) (z i) * X q) N).symm.trans
        (Finset.sum_congr rfl (fun q _ => by simp [X]))
  funext p
  simpa only [X,dif_pos p.isLt,Fin.eta,Pi.zero_apply] using
    fourier_zero hm he hle hi hz hn X hs p.val p.isLt

theorem chart_injective {I J S : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial S ℂ)) (x₀ : S → ℂ)
    (h₀ : Function.Injective (M.map (eval x₀)).mulVec) :
    Chart (fun x => Function.Injective (M.map (eval x)).mulVec) := by
  classical
  obtain ⟨g,hg⟩ := (M.map (eval x₀)).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₀)
  let B := LinearMap.toMatrix' g
  let A := B.map (C : ℂ →+* MvPolynomial S ℂ) * M
  have ha (x : S → ℂ) : A.map (eval x) = B * M.map (eval x) := by
    have hb : (B.map (C : ℂ →+* MvPolynomial S ℂ)).map (eval x) = B := by
      ext i j; simp [Matrix.map_apply]
    unfold A
    rw [Matrix.map_mul,hb]
  have hx : Function.Surjective (A.map (eval x₀)).mulVec := by
    intro y
    refine ⟨y,?_⟩
    rw [ha,← Matrix.mulVec_mulVec,show B = _ from rfl,LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hg y
  refine (chart_surjective A x₀ hx).mono fun x h => ?_
  have hin := Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.mulVec_surjective_iff_isUnit.mp h)
  intro v w hv
  apply hin
  rw [ha,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hv]

theorem distinct_nodes (m : ℕ) : Chart (fun t : Fin m → ℂ =>
    Function.Injective t ∧ ∀ i, t i ≠ 0) := by
  have ha : Chart (fun t : Fin m → ℂ => ∀ i, t i ≠ 0) := by
    apply Chart.all
    intro i
    exact ⟨X i,X_ne_zero i,fun t h => by simpa using h⟩
  have hb : Chart (fun t : Fin m → ℂ => ∀ i j, i ≠ j → t i ≠ t j) := by
    apply Chart.all
    intro i
    apply Chart.all
    intro j
    by_cases h : i = j
    · exact ⟨1,one_ne_zero,fun _ _ h' => False.elim (h' h)⟩
    refine ⟨X i-X j,sub_ne_zero.mpr (X_injective.ne h),fun t ht _ => ?_⟩
    simpa [sub_ne_zero] using ht
  exact (hb.pair ha).mono fun _ h => ⟨fun i j he => by_contra fun h' => h.1 i j h' he,h.2⟩

theorem distinct_rank (hm : 0<m) (he : 0<e) (hle : e≤m) (hn : N≤n*m) :
    ∃ t z : Fin m → ℂ, Function.Injective t ∧ (∀ i, t i ≠ 0) ∧
      Function.Injective (evalMatrix N e n t z).mulVec := by
  obtain ⟨z,hi,hz⟩ := nodes hm
  let A : Matrix (Fin n × Fin m) (Fin N) (MvPolynomial (Fin m) ℂ) := Matrix.of
    (fun x q => if touches m e x.1.val q.val then
      (X x.2)^(q.val/e-x.1.val*m/e)*C ((z x.2)^(q.val%e)) else 0)
  have ha (t : Fin m → ℂ) : A.map (eval t) = evalMatrix N e n t z := by
    ext x q
    by_cases h : touches m e x.1.val q.val <;>
      simp [A,evalMatrix,Matrix.map_apply,row,h]
  have hw : Function.Injective (A.map (eval (fun i => (z i)^e))).mulVec := by
    rw [ha]
    exact witness hm he hle hi hz hn
  obtain ⟨t,⟨ht,ht'⟩,hin⟩ :=
    ((distinct_nodes m).pair (chart_injective A (fun i => (z i)^e) hw)).ex
  rw [ha] at hin
  exact ⟨t,z,ht,ht',hin⟩

end
#print axioms chart_injective
#print axioms distinct_rank
end RectangularH3.Packet.Bin
