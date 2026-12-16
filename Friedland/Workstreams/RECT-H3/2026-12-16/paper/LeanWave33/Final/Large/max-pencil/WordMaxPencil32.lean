import WordRanks31
import Mathlib.Data.Nat.Find

/-! A maximal-rank matrix pencil determines a single linear movement
    modulo the original column span. This is the extra compatibility
    needed to count *all* kernel directions, not just one. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {V W Y : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
  {I J : Type*} [Fintype I] [Fintype J]

theorem through_image32 (A : V →ₗ[ℂ] W) (B : V →ₗ[ℂ] Y)
    (h : LinearMap.ker A ≤ LinearMap.ker B) :
    ∃ D : W →ₗ[ℂ] Y, ∀ x, D (A x) = B x := by
  let U := LinearMap.ker A
  let f := U.liftQ A le_rfl
  have hf : LinearMap.ker f = ⊥ := Submodule.ker_liftQ_eq_bot' _ _ rfl
  let g := U.liftQ B h
  refine ⟨g.comp f.leftInverse,?_⟩
  intro x
  change g (f.leftInverse (f (U.mkQ x))) = g (U.mkQ x)
  rw [LinearMap.leftInverse_apply_of_inj hf]

theorem pencil_descent32 (A B : Matrix I J ℂ)
    (hm : ∀ t : ℂ, Gale.rankC (A+t • B) ≤ Gale.rankC A)
    (f : (I → ℂ) →ₗ[ℂ] Y) (hf : LinearMap.range A.mulVecLin ≤ LinearMap.ker f) :
    ∃ D : (I → ℂ) →ₗ[ℂ] Y, ∀ j, D (A.col j) = f (B.col j) := by
  classical
  let P : Matrix I J (MvPolynomial Unit ℂ) :=
    Matrix.of fun i j => C (A i j) + X () * C (B i j)
  have he (x : Unit → ℂ) : P.map (eval x) = A+x () • B := by
    apply Matrix.ext
    intro i j
    simp [P]
  have he0 : P.map (eval 0) = A := by rw [he,Pi.zero_apply,zero_smul,add_zero]
  have he1 : (P.map (pderiv ())).map (eval 0) = B := by
    apply Matrix.ext
    intro i j
    simp [P]
  have hp (x : Unit → ℂ) : Gale.rankC (P.map (eval x)) ≤ Gale.rankC (P.map (eval 0)) := by
    rw [he0,he]
    exact hm _
  have hk : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (f.comp B.mulVecLin) := by
    intro v hv
    have h := jet_range28 P 0 hp () v (by rw [he0];exact LinearMap.mem_ker.mp hv)
    rw [he0,he1] at h
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hf h))
  obtain ⟨D,hD⟩ := through_image32 _ _ hk
  refine ⟨D,?_⟩
  intro j
  have h : D (A.mulVec (Pi.single j 1)) = f (B.mulVec (Pi.single j 1)) :=
    hD (Pi.single j 1)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at h
  exact h

#print axioms through_image32
#print axioms pencil_descent32
end
end RectangularH3.FortyEight


/-! Select one equivariant polynomial word with largest possible span.
    The maximality ranges over all equivariant polynomial words and all
    specializations. At *free* marks of maximal Jacobian rank it also
    ranges over every single genuine vector of the actual kernel, by
    the orbit interpolation theorem. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r H : ℕ}

def WordMax32 (r a b c H : ℕ) : Prop :=
  ∀ (v : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ), WordSym31 v → WordKer31 v →
    finrank ℂ (wordSpace31 v z) ≤ r+H

theorem word_maximum32 (hs : Strict a b c) (hf : ¬ SpanAt a b c) :
    ∃ (u : KernelWord31 (expected a b c) a b c) (H : ℕ), WordSym31 u ∧ WordKer31 u ∧
      0 < H ∧ H < deficit a b c ∧ WordMax32 (expected a b c) a b c H ∧
      Contact.Generic (fun z => finrank ℂ (wordSpace31 u z) = expected a b c + H) := by
  classical
  let r := expected a b c
  let P (n : ℕ) := ∃ (v : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ),
    WordSym31 v ∧ WordKer31 v ∧ finrank ℂ (wordSpace31 v z) = n
  have hb (n) (hn : P n) : n < a*b := by
    obtain ⟨v,z,_,hv,rfl⟩ := hn
    obtain ⟨x,hx,hx'⟩ := ((max_rank28 (wordMatrix31 v)).and (proper_actual28 hf)).nonempty
    have hle : wordSpace31 v x ≤ trueSpace28 x := by
      refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro _ ⟨j,rfl⟩
      exact true_component28 x j _ (hv x)
    have h := (Submodule.finrank_mono hle).trans_lt hx'
    rw [word_rank31] at h ⊢
    exact (hx z).trans_lt h
  obtain ⟨v,K,hv,hk,hK,_,hgen⟩ := word_interval31 hs hf
  obtain ⟨x,hx⟩ := hgen.nonempty
  have hp : P (r+K) := ⟨v,x,hv,hk,hx⟩
  let n := Nat.findGreatest P (a*b)
  have hn : P n := Nat.findGreatest_spec (hb _ hp).le hp
  have hn' : r+K ≤ n := Nat.le_findGreatest (hb _ hp).le hp
  have htop := hb _ hn
  have hmax (w : KernelWord31 r a b c) z (hsym : WordSym31 w) (hker : WordKer31 w) :
      finrank ℂ (wordSpace31 w z) ≤ n := by
    have hP : P (finrank ℂ (wordSpace31 w z)) := ⟨w,z,hsym,hker,rfl⟩
    exact Nat.le_findGreatest (hb _ hP).le hP
  obtain ⟨u,z,hsym,hker,hz⟩ := hn
  have he : r + (n-r) = n := Nat.add_sub_of_le (by omega)
  refine ⟨u,n-r,hsym,hker,by omega,?_,?_,?_⟩
  · change n-r < a*b-r
    omega
  · change WordMax32 r a b c (n-r)
    unfold WordMax32
    rw [he]
    exact hmax
  · apply (max_rank28 (wordMatrix31 u)).mono
    intro y hy
    change finrank ℂ (wordSpace31 u y) = r + (n-r)
    rw [he]
    refine le_antisymm (hmax u y hsym hker) ?_
    rw [← hz,word_rank31,word_rank31]
    exact hy z

#print axioms word_maximum32
end
end RectangularH3.FortyEight
