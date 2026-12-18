import PacketSlots
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import NearRepRawSource153

namespace RectangularH3.SmallWide.RepForeground155
open Matrix LinearMap Submodule Module
open scoped Matrix BigOperators
noncomputable section

private theorem transpose_surj_of_inj {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (h : Function.Injective A.mulVec) :
    Function.Surjective A.transpose.mulVec := by
  have hA : A.rank=Fintype.card J := by
    rw [Matrix.rank,LinearMap.finrank_range_of_inj h,Module.finrank_pi]
  change Function.Surjective A.transpose.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change (A.transpose).rank=Module.finrank ℂ (J→ℂ)
  rw [Matrix.rank_transpose,hA,Module.finrank_pi]

private theorem inj_of_transpose_surj {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (h : Function.Surjective A.transpose.mulVec) :
    Function.Injective A.mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  have hM : B.transpose*A=1 := by
    have he := congrArg Matrix.transpose hB
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using he
  intro u v huv
  have he := congrArg B.transpose.mulVec huv
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hM,Matrix.one_mulVec,Matrix.one_mulVec] at he
  exact he

/-- The different marked column lists are held fixed. Only the one
common receiver map on the surviving quotient is chosen. -/
theorem preserve_projected_lists {G : Type*} [Fintype G] {m k : ℕ} {d : G→ℕ}
    (A : ∀ g,Matrix (Fin m) (Fin (d g)) ℂ)
    (hA : ∀ g,Function.Injective (A g).mulVec) (hsize : ∀ g,d g≤k) :
    ∃ Q : Matrix (Fin k) (Fin m) ℂ,
      ∀ g,Function.Injective (Q*A g).mulVec := by
  let Z (g : G) : Matrix (Fin 0) (Fin k) ℂ := 0
  have hZ (g : G) : Function.Surjective (Z g).mulVec := by
    intro x
    exact ⟨0,funext fun i => i.elim0⟩
  have hb : ∀ g,Function.Surjective (A g).transpose.mulVec := fun g =>
    transpose_surj_of_inj (A g) (hA g)
  obtain ⟨U,hU⟩ := RectangularH3.Packet.simultaneous_slots Z (fun g => (A g).transpose)
    hZ hb (fun g => by simpa only [zero_add] using hsize g)
  refine ⟨U.transpose,fun g => inj_of_transpose_surj _ ?_⟩
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  intro z
  obtain ⟨x,hx⟩ := hU g (Sum.elim (fun _ => 0) z)
  refine ⟨x,?_⟩
  rw [RectangularH3.Packet.stackRows_mulVec] at hx
  funext j
  exact congrFun hx (Sum.inr j)

/-- Force the same common projection onto by including one actual
coordinate test of width k. It is not picked again after foreground. -/
theorem preserve_projected_lists_onto {G : Type*} [Fintype G] {m k : ℕ} {d : G→ℕ}
    (A : ∀ g,Matrix (Fin m) (Fin (d g)) ℂ)
    (hA : ∀ g,Function.Injective (A g).mulVec) (hsize : ∀ g,d g≤k) (hk : k≤m) :
    ∃ Q : Matrix (Fin k) (Fin m) ℂ,
      Function.Surjective Q.mulVec ∧ ∀ g,Function.Injective (Q*A g).mulVec := by
  let i : Fin k→Fin m := Fin.castLE hk
  let E := (1 : Matrix (Fin m) (Fin m) ℂ).submatrix _root_.id i
  have hEi (x : Fin k→ℂ) (j : Fin k) : E.mulVec x (i j)=x j := by
    change (∑ l, (1 : Matrix (Fin m) (Fin m) ℂ) (i j) (i l)*x l)=x j
    rw [Fintype.sum_eq_single j]
    · simp
    · intro l hl
      have hh : i j ≠ i l := fun e => hl ((Fin.castLE_injective hk) e).symm
      simp [hh]
  have hEinj : Function.Injective E.mulVec := by
    intro x y h
    funext j
    exact (hEi x j).symm.trans ((congrFun h (i j)).trans (hEi y j))
  let d' (g : Option G) := g.elim k d
  let A' (g : Option G) : Matrix (Fin m) (Fin (d' g)) ℂ :=
    match g with
    | none => E
    | some t => A t
  have hA' (g : Option G) : Function.Injective (A' g).mulVec := by
    cases g with
    | none => exact hEinj
    | some g => exact hA g
  have hsize' (g : Option G) : d' g≤k := by
    cases g with
    | none => exact le_rfl
    | some g => exact hsize g
  obtain ⟨Q,hQ⟩ := preserve_projected_lists A' hA' hsize'
  have hQE : Function.Injective (Q*E).mulVec := hQ none
  have hh := Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hQE)
  refine ⟨Q,?_ ,fun g => hQ (some g)⟩
  intro y
  obtain ⟨u,hu⟩ := hh y
  exact ⟨E.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

variable {G T : Type*} [Fintype G] [DecidableEq T]
variable {d : G→ℕ} {k : ℕ}
variable {Cols : G→Type*} [∀ g,Fintype (Cols g)]

/-- Literal tensor columns at independent third-axis coordinate marks.
All tests at one slot are the columns of the indicated middle bank. -/
def literalThirdSlots (τ : G↪T) (A : ∀ g,Matrix (Fin k) (Cols g) ℂ) :
    Matrix (Fin k×T) (Σ g,Cols g) ℂ :=
  Matrix.of fun it gj => if it.2=τ gj.1 then A gj.1 it.1 gj.2 else 0

theorem literalThirdSlots_at (τ : G↪T) (A : ∀ g,Matrix (Fin k) (Cols g) ℂ)
    (x : (Σ g,Cols g)→ℂ) (g : G) (i : Fin k) :
    (literalThirdSlots τ A).mulVec x (i,τ g)=(A g).mulVec (fun j => x ⟨g,j⟩) i := by
  classical
  let f : (Σ j,Cols j)→ℂ := fun gj =>
    (if τ g=τ gj.1 then A gj.1 i gj.2 else 0)*x gj
  change (∑ gj,f gj) = ∑ j,A g i j*x ⟨g,j⟩
  rw [Fintype.sum_sigma f]
  rw [Fintype.sum_eq_single g]
  · simp [f]
  · intro h hh
    simp [f,Ne.symm hh]

theorem literalThirdSlots_injective (τ : G↪T) (A : ∀ g,Matrix (Fin k) (Cols g) ℂ)
    (hA : ∀ g,Function.Injective (A g).mulVec) : Function.Injective (literalThirdSlots τ A).mulVec := by
  intro x y h
  funext j
  obtain ⟨g,j⟩ := j
  have he : (A g).mulVec (fun j => x ⟨g,j⟩)=(A g).mulVec (fun j => y ⟨g,j⟩) := by
    funext i
    exact (literalThirdSlots_at τ A x g i).symm.trans
      ((congrFun h (i,τ g)).trans (literalThirdSlots_at τ A y g i))
  exact congrFun (hA g he) j

/-- Actual projected-slot foreground rank after imposing the marked kernel.
The same receiving map preserves every *given* middle-bank test, and the
literal third factors separate them. The quotient R is held fixed, as are
all of its initial physical labels. -/
theorem local_foreground_after_fixed_mark {m n w : ℕ} (τ : G↪T)
    (R : Matrix (Fin n) (Fin m) ℂ) (Z : Matrix (Fin m) (Fin w) ℂ)
    (A : ∀ g,Matrix (Fin m) (Fin (d g)) ℂ)
    (hZ : R*Z=0) (hA : ∀ g,Function.Injective (R*A g).mulVec) (hn : ∀ g,d g≤k) :
    ∃ Q : Matrix (Fin k) (Fin m) ℂ, Q*Z=0 ∧
      Function.Injective (literalThirdSlots τ (fun g => Q*A g)).mulVec := by
  obtain ⟨P,hP⟩ := preserve_projected_lists (fun g => R*A g) hA hn
  refine ⟨P*R,?_ ,literalThirdSlots_injective τ (fun g => (P*R)*A g) ?_⟩
  · rw [Matrix.mul_assoc,hZ,Matrix.mul_zero]
  · intro g
    rw [Matrix.mul_assoc]
    exact hP g

#print axioms preserve_projected_lists
#print axioms literalThirdSlots_injective
#print axioms local_foreground_after_fixed_mark
end
end RectangularH3.SmallWide.RepForeground155

namespace RectangularH3.SmallWide.RepForeground155
open Matrix LinearMap Submodule Module
open scoped Matrix BigOperators
noncomputable section
variable {I D B : Type*} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]

def oneLabel (j : I) : Matrix I Unit ℂ :=
  Matrix.of fun i _ => if i=j then 1 else 0

def labelWeight (W : Matrix I D ℂ) (j : I) : Matrix Unit D ℂ :=
  Matrix.of fun _ w => W j w

/-- Actual core coefficients at linear velocity v=s. The evaluated
label is omitted exactly, rather than inserted as a free row. -/
def primaryDivided (W : Matrix I D ℂ) (s : I→ℂ) (j : I) : Matrix I D ℂ :=
  Matrix.of fun i w => if i=j then 0 else ((s i-s j)/(s i-s j))*W i w

def primaryLiteral (Y : Matrix B I ℂ) (W : Matrix I D ℂ) (s : I→ℂ) (j : I) :
    Matrix B (Unit⊕D) ℂ :=
  Matrix.fromCols (Y*oneLabel j) (Y*primaryDivided W s j)

def primaryEnlarged (Y : Matrix B I ℂ) (W : Matrix I D ℂ) (j : I) :
    Matrix B (Unit⊕D) ℂ :=
  Matrix.fromCols (Y*oneLabel j) (Y*W)

theorem actual_oneLabel (Y : Matrix B I ℂ) (j : I) (i : B) :
    (Y*oneLabel j) i ()=Y i j := by
  change (∑ l,Y i l*(if l=j then 1 else 0))=Y i j
  rw [Fintype.sum_eq_single j]
  · simp
  · intro l hl
    simp [hl]

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem primaryDivided_restore (W : Matrix I D ℂ) (s : I→ℂ)
    (hs : Function.Injective s) (j : I) :
    primaryDivided W s j+oneLabel j*labelWeight W j=W := by
  ext i w
  change (if i=j then 0 else ((s i-s j)/(s i-s j))*W i w)+
    (∑ _ : Unit,(if i=j then (1:ℂ) else 0)*W j w)=W i w
  by_cases e : i=j
  · subst i
    simp
  · have h := sub_ne_zero.mpr (fun k => e (hs k))
    simp [e,div_self h]

/-- Restoring the actual ordinary column is an invertible triangular
column operation, not enlarging or substituting the primary row set. -/
theorem primary_literal_injective (Y : Matrix B I ℂ) (W : Matrix I D ℂ)
    (s : I→ℂ) (hs : Function.Injective s) (j : I)
    (h : Function.Injective (primaryEnlarged Y W j).mulVec) :
    Function.Injective (primaryLiteral Y W s j).mulVec := by
  let S := Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (labelWeight W j) 0 (1 : Matrix D D ℂ)
  have hS : S.det≠0 := by
    unfold S
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,one_mul]
    exact one_ne_zero
  have hSout := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hS.isUnit)
  have hprod : primaryLiteral Y W s j*S=primaryEnlarged Y W j := by
    unfold primaryLiteral primaryEnlarged S
    rw [Matrix.fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,add_zero,
      Matrix.mul_one,Matrix.mul_assoc,← Matrix.mul_add]
    have hp := primaryDivided_restore W s hs j
    rw [add_comm (oneLabel j*labelWeight W j),hp]
  intro x y he
  obtain ⟨u,hu⟩ := hSout x
  obtain ⟨v,hv⟩ := hSout y
  have hh : (primaryEnlarged Y W j).mulVec u=(primaryEnlarged Y W j).mulVec v := by
    rw [← hprod,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hu,hv,he]
  rw [← hu,← hv,h hh]

#print axioms actual_oneLabel
#print axioms primaryDivided_restore
#print axioms primary_literal_injective
end
end RectangularH3.SmallWide.RepForeground155

namespace RectangularH3.SmallWide.RepForeground155
open Matrix LinearMap Submodule Module
open scoped Matrix BigOperators
noncomputable section

theorem preserve_heterogeneous_projected_lists_onto
    {G : Type*} [Fintype G] {m k : ℕ} {C : G→Type*} [∀ g,Fintype (C g)]
    (A : ∀ g,Matrix (Fin m) (C g) ℂ)
    (hA : ∀ g,Function.Injective (A g).mulVec)
    (hsize : ∀ g,Fintype.card (C g)≤k) (hk : k≤m) :
    ∃ Q : Matrix (Fin k) (Fin m) ℂ,
      Function.Surjective Q.mulVec ∧ ∀ g,Function.Injective (Q*A g).mulVec := by
  classical
  let e (g : G) := Fintype.equivFin (C g)
  let A' (g : G) := (A g).submatrix _root_.id (e g).symm
  have he (g : G) (x : Fin (Fintype.card (C g))→ℂ) :
      (A' g).mulVec x=(A g).mulVec (x ∘ e g) :=
    Matrix.submatrix_mulVec_equiv (A g) x _root_.id (e g).symm
  have hi (g : G) : Function.Injective (A' g).mulVec := by
    intro x y h
    rw [he,he] at h
    have hh := hA g h
    funext j
    obtain ⟨i,rfl⟩ := (e g).surjective j
    exact congrFun hh i
  obtain ⟨Q,hQ,hq⟩ := preserve_projected_lists_onto A' hi hsize hk
  refine ⟨Q,hQ,fun g x y hxy => ?_⟩
  let u := x ∘ (e g).symm
  let v := y ∘ (e g).symm
  have hu : u ∘ e g=x := by funext i; simp [u,Function.comp_apply]
  have hv : v ∘ e g=y := by funext i; simp [v,Function.comp_apply]
  have hp : (Q*A' g).mulVec u=(Q*A' g).mulVec v := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he,he,hu,hv,Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec,hxy]
  have hh := hq g hp
  funext i
  rw [← hu,← hv]
  exact congrFun (congrArg (fun f => f ∘ e g) hh) i

universe repwidth

def RepForegroundCols {Gp Gs : Type*} (Dp Ds : Type repwidth) (g : Gp⊕Gs) : Type repwidth :=
  g.elim (fun _ => Unit⊕Dp) (fun _ => Unit⊕Ds)

instance {Gp Gs : Type*} {Dp Ds : Type repwidth} [Fintype Dp] [Fintype Ds] (g : Gp⊕Gs) :
    Fintype (RepForegroundCols Dp Ds g) := by cases g <;> simp only [RepForegroundCols,Sum.elim_inl,Sum.elim_inr] <;> infer_instance

section Actual
variable {Cp Cs Es Gp Gs T : Type*} {Dp Ds : Type repwidth}
variable [Fintype Cp] [DecidableEq Cp] [Fintype Cs] [DecidableEq Cs]
variable [Fintype Es] [DecidableEq Es] [Fintype Dp] [DecidableEq Dp] [Fintype Ds]
variable [Fintype Gp] [Fintype Gs] [DecidableEq T]
variable {m n k w : ℕ}

/-- The secondary whole columns are the real Cauchy plane at the
one repeated slope and the actual exceptional ordinary column. The
ordinary label lies in the external source part, coefficients in core. -/
def wholeSecondaryBank {B : Type*} (Y : Matrix B (Cs⊕Es) ℂ)
    (W : Matrix Cs Ds ℂ) (s : Cs→ℂ) (t : ℂ) (j : Es) : Matrix B (Unit⊕Ds) ℂ :=
  Matrix.fromCols (Y*oneLabel (Sum.inr j))
    (Y*(RectangularH3.SmallWide.RepChart153.sourceCoreOnly
      (RectangularH3.SmallWide.RepChart153.sourceCauchy s t W) : Matrix (Cs⊕Es) Ds ℂ))

/-- A single receiving local physical foreground for the independent
projected-slot arm of REP. The base raw physical charts Yp,Ys and the
protected marked intersection Z are fixed. The chosen receiving map Q
is onto, kills that same Z, and its actual v=s primary and whole
Cauchy secondary tangent columns are independent simultaneously. -/
theorem actual_core_whole_foreground
    (R : Matrix (Fin n) (Fin m) ℂ) (Z : Matrix (Fin m) (Fin w) ℂ)
    (Yp : Matrix (Fin m) Cp ℂ) (Ys : Matrix (Fin m) (Cs⊕Es) ℂ)
    (Wp : Matrix Cp Dp ℂ) (Ws : Matrix Cs Ds ℂ)
    (sp : Cp→ℂ) (ss : Cs→ℂ) (t₀ : ℂ)
    (evalP : Gp→Cp) (evalS : Gs→Es) (τ : Gp⊕Gs↪T)
    (hR : Function.Surjective R.mulVec) (hZ : R*Z=0) (hs : Function.Injective sp)
    (hk : k≤n) (hkp : 1+Fintype.card Dp≤k) (hks : 1+Fintype.card Ds≤k)
    (hP : ∀ i,Function.Injective (primaryEnlarged (R*Yp) Wp (evalP i)).mulVec)
    (hS : ∀ i,Function.Injective (wholeSecondaryBank (R*Ys) Ws ss t₀ (evalS i)).mulVec) :
    ∃ Q : Matrix (Fin k) (Fin m) ℂ, Function.Surjective Q.mulVec ∧ Q*Z=0 ∧
      let C := (RepForegroundCols Dp Ds : Gp⊕Gs→Type _)
      let A : ∀ g,Matrix (Fin k) (C g) ℂ := fun g =>
        match g with
        | .inl i => primaryLiteral (Q*Yp) Wp sp (evalP i)
        | .inr i => wholeSecondaryBank (Q*Ys) Ws ss t₀ (evalS i)
      Function.Injective (literalThirdSlots τ A).mulVec := by
  let C := (RepForegroundCols Dp Ds : Gp⊕Gs→Type _)
  let A : ∀ g,Matrix (Fin n) (C g) ℂ := fun g =>
    match g with
    | .inl i => primaryEnlarged (R*Yp) Wp (evalP i)
    | .inr i => wholeSecondaryBank (R*Ys) Ws ss t₀ (evalS i)
  have ha (g : Gp⊕Gs) : Function.Injective (A g).mulVec := by
    cases g with
    | inl i => exact hP i
    | inr i => exact hS i
  have hz (g : Gp⊕Gs) : Fintype.card (C g)≤k := by
    cases g with
    | inl i => simpa [C,RepForegroundCols] using hkp
    | inr i => simpa [C,RepForegroundCols] using hks
  obtain ⟨P,hP₀,hA⟩ := preserve_heterogeneous_projected_lists_onto A ha hz hk
  let Q := P*R
  have hQ : Function.Surjective Q.mulVec := by
    intro y
    obtain ⟨x,hx⟩ := hP₀ y
    obtain ⟨u,hu⟩ := hR x
    refine ⟨u,?_⟩
    change (P*R).mulVec u=y
    rw [← Matrix.mulVec_mulVec,hu,hx]
  refine ⟨Q,hQ,?_ ,?_⟩
  · change (P*R)*Z=0
    rw [Matrix.mul_assoc,hZ,Matrix.mul_zero]
  · apply literalThirdSlots_injective
    intro g
    cases g with
    | inl i =>
      apply primary_literal_injective (Q*Yp) Wp sp hs (evalP i)
      have he := hA (.inl i)
      change Function.Injective (P*primaryEnlarged (R*Yp) Wp (evalP i)).mulVec at he
      unfold primaryEnlarged at he ⊢
      rw [Matrix.mul_fromCols] at he
      simpa only [← Matrix.mul_assoc, Q] using he
    | inr i =>
      change Function.Injective (wholeSecondaryBank (Q*Ys) Ws ss t₀ (evalS i)).mulVec
      have he := hA (.inr i)
      change Function.Injective (P*wholeSecondaryBank (R*Ys) Ws ss t₀ (evalS i)).mulVec at he
      unfold wholeSecondaryBank at he ⊢
      rw [Matrix.mul_fromCols] at he
      simpa only [← Matrix.mul_assoc, Q] using he

#print axioms preserve_heterogeneous_projected_lists_onto
#print axioms actual_core_whole_foreground
end Actual
end
end RectangularH3.SmallWide.RepForeground155

namespace RectangularH3.SmallWide.RepForeground155
open Matrix LinearMap Submodule Module
open scoped Matrix BigOperators
noncomputable section

/-- The surviving middle quotient is cut by the actual protected
columns Z. It does not cut additional directions. -/
theorem quotient_of_literal_mark {m w n : ℕ} (Z : Matrix (Fin m) (Fin w) ℂ)
    (hZ : Function.Injective Z.mulVec) (hdim : n+w=m) :
    ∃ R : Matrix (Fin n) (Fin m) ℂ, Function.Surjective R.mulVec ∧
       LinearMap.ker R.mulVecLin=LinearMap.range Z.mulVecLin ∧ R*Z=0 := by
  let U := LinearMap.range Z.mulVecLin
  have hd : finrank ℂ U=w := by
    change finrank ℂ (LinearMap.range Z.mulVecLin)=w
    rw [LinearMap.finrank_range_of_inj hZ,finrank_pi,Fintype.card_fin]
  have hu := U.finrank_quotient_add_finrank
  rw [hd,finrank_pi,Fintype.card_fin] at hu
  let e : ((Fin m→ℂ) ⧸ U) ≃ₗ[ℂ] (Fin n→ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin]; omega)
  let L := e.toLinearMap.comp U.mkQ
  let R := LinearMap.toMatrix' L
  have hL : R.mulVecLin=L := Matrix.toLin'_toMatrix' L
  have hk : LinearMap.ker R.mulVecLin=U := by
    rw [hL]
    ext x
    change e (U.mkQ x)=0 ↔ x∈U
    rw [show e (U.mkQ x)=0 ↔ U.mkQ x=0 by simpa only [map_zero] using
      (e.injective.eq_iff (a:=U.mkQ x) (b:=0))]
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  have hs : Function.Surjective R.mulVec := by
    change Function.Surjective R.mulVecLin
    rw [hL]
    exact e.surjective.comp U.mkQ_surjective
  refine ⟨R,hs,hk,?_⟩
  ext i j
  have hz : Z.col j∈U := by
    change Z.col j∈LinearMap.range Z.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self _)
  have he : R.mulVec (Z.col j)=0 := by
    change R.mulVecLin (Z.col j)=0
    apply LinearMap.mem_ker.mp
    rwa [hk]
  exact congrFun he i

/-- The actual primary owner misses the protected secondary incidence:
its only intersection with the actual secondary owner is the full
marked plane, which misses the exceptional Cauchy mark. -/
theorem primary_misses_actual_secondary_mark {B I J K W D : Type*}
    [Fintype B] [Fintype I] [Fintype J] [Fintype W] [Fintype D]
    (R : Matrix K B ℂ) (Yp : Matrix B I ℂ) (Ys : Matrix B J ℂ)
    (W : Matrix J W ℂ) (Z : Matrix J D ℂ)
    (hYp : Function.Injective Yp.mulVec) (hYs : Function.Injective Ys.mulVec)
    (hR : LinearMap.ker R.mulVecLin=LinearMap.range (Ys*Z).mulVecLin)
    (hinter : LinearMap.range Yp.mulVecLin ⊓ LinearMap.range Ys.mulVecLin =
      LinearMap.range (Ys*W).mulVecLin)
    (hmarks : Disjoint (LinearMap.range W.mulVecLin) (LinearMap.range Z.mulVecLin)) :
    Function.Injective (R*Yp).mulVec := by
  change Function.Injective (R*Yp).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have hy : Yp.mulVec x ∈ LinearMap.range (Ys*Z).mulVecLin := by
    rw [← hR]
    apply LinearMap.mem_ker.mpr
    have hh := LinearMap.mem_ker.mp hx
    change (R*Yp).mulVec x=0 at hh
    change R.mulVec (Yp.mulVec x)=0
    exact (Matrix.mulVec_mulVec x R Yp).trans hh
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp hy
  have hm : Yp.mulVec x ∈ LinearMap.range (Ys*W).mulVecLin := by
    rw [← hinter]
    refine ⟨LinearMap.mem_range.mpr ⟨x,rfl⟩,LinearMap.mem_range.mpr ⟨Z.mulVec z,?_⟩⟩
    change (Ys*Z).mulVec z=Yp.mulVec x at hz
    change Ys.mulVec (Z.mulVec z)=Yp.mulVec x
    exact (Matrix.mulVec_mulVec z Ys Z).trans hz
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp hm
  have hzw : W.mulVec w=Z.mulVec z := by
    apply hYs
    change (Ys*W).mulVec w=Yp.mulVec x at hw
    change (Ys*Z).mulVec z=Yp.mulVec x at hz
    exact ((Matrix.mulVec_mulVec w Ys W).trans hw).trans ((Matrix.mulVec_mulVec z Ys Z).trans hz).symm
  have hz0 : Z.mulVec z=0 := by
    have ha : Z.mulVec z ∈ LinearMap.range W.mulVecLin :=
      LinearMap.mem_range.mpr ⟨w,hzw⟩
    have hb : Z.mulVec z ∈ LinearMap.range Z.mulVecLin :=
      LinearMap.mem_range.mpr ⟨z,rfl⟩
    exact Submodule.disjoint_def.mp hmarks _ ha hb
  change (Ys*Z).mulVec z=Yp.mulVec x at hz
  rw [← Matrix.mulVec_mulVec,hz0,Matrix.mulVec_zero] at hz
  change x=0
  exact hYp (hz.symm.trans (Matrix.mulVec_zero Yp).symm)

#print axioms quotient_of_literal_mark
#print axioms primary_misses_actual_secondary_mark
end
end RectangularH3.SmallWide.RepForeground155
