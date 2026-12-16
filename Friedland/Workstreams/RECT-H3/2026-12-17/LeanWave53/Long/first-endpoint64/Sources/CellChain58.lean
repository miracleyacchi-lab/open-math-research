import ChainSlots58

/-! The actual point of the parameter space used for simultaneous control.
The adjacent equations and the endpoint equations are radial vectors,
not additional free linear constraints. -/
namespace RectangularH3.FortyEight
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ}

def theta58 (g : Fin n) : ℂ := ((g.val+1 : ℕ) : ℂ)
def beta58 (i : Scalar n h) : ℂ := ((((Fintype.equivFin _) i).val+1 : ℕ) : ℂ)
def lam58 (i : Scalar n h) : ℂ := beta58 i + theta58 i.1

theorem theta_inj58 : Function.Injective (@theta58 n) := by
  intro i j he
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=ℂ) he))

theorem beta_inj58 : Function.Injective (@beta58 n h) := by
  intro i j he
  apply (Fintype.equivFin _).injective
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=ℂ) he))

theorem beta_ne58 (i : Scalar n h) : beta58 i ≠ 0 := by
  unfold beta58
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem joint_ne58 (i : Scalar n h) (g : Fin n) : beta58 i + theta58 g ≠ 0 := by
  rw [beta58,theta58,← Nat.cast_add]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem lam_ne58 (i : Scalar n h) : lam58 i ≠ 0 := joint_ne58 i _

theorem lam_separate58 {i j : Scalar n h} (he : i.1=j.1) (hn : i≠j) :
    lam58 i-lam58 j ≠ 0 := by
  apply sub_ne_zero.mpr
  unfold lam58
  rw [he]
  exact fun h => hn (beta_inj58 (add_right_cancel h))

namespace Chain58
variable (D : Chain58 a b r d n h)

def mu (i : Scalar n h) : Rows n D.m → ℂ :=
  Sum.elim (Sum.elim (fun g => if g=i.1 then lam58 i else 0) (fun _ => 1)) (fun _ => 1)

def scalarX (i : Scalar n h) (l : Rows n D.m) : Fin a → ℂ :=
  atom52 (D.row l) - D.mu i l • atom52 D.zero
def selectX (i : Scalar n h) : Fin a → ℂ :=
  atom52 (D.p i.1) - lam58 i • atom52 D.zero
def shifted (g : Fin n) : Fin a → ℂ :=
  atom52 (D.p g) - theta58 g • atom52 D.zero
def privateX (g : Fin n) (j : Fin (h+2)) : Fin a → ℂ :=
  atom52 (D.q g) - (j.val : ℂ) • atom52 D.zero - (j.val : ℂ) • D.shifted g
def jointX (g : Fin n) (j : Fin (h+1)) : Fin a → ℂ :=
  atom52 (D.q g) - (j.val : ℂ) • atom52 D.zero - ((j.val : ℂ)+1) • D.shifted g
def glueX (g : Fin n) : Fin a → ℂ := atom52 (D.p g) - atom52 (D.p D.base)

def rowsAt : Labels n h d D.m D.s D.base → Fin a → ℂ :=
  Sum.elim (fun v => D.scalarX v.1 v.2)
    (Sum.elim (fun v => Sum.elim (D.privateX v.1.1) (D.jointX v.1.1) v.2)
      (Sum.elim (fun v => D.glueX v.1.val)
        (Sum.elim (fun v => atom52 (D.row v.2)) (fun v => atom52 (D.aux v.1)))))

def colsAt : Labels n h d D.m D.s D.base → Fin b → ℂ :=
  Sum.elim (fun v => atom52 (D.scalar v.1))
    (Sum.elim (fun v => Sum.elim (fun j => atom52 (D.cell v.1.2 j))
      (fun j => atom52 (D.cell v.1.2 j.castSucc) + atom52 (D.cell v.1.2 j.succ)) v.2)
      (Sum.elim (fun v => atom52 (D.cell v.2 (Fin.last (h+1))))
        (Sum.elim (fun v => atom52 (D.spare v.1))
          (fun v => atom52 (D.cell v.2.1 v.2.2)))))

def point (v : Marks25 r a b) : ℂ :=
  Sum.elim (D.rowsAt (D.R.symm v.1)) (D.colsAt (D.R.symm v.1)) v.2

abbrev Z : Submodule ℂ (Pair31 a b) := Layout52.rad D.point
abbrev T (l : Fin r) : Submodule ℂ (Pair31 a b) := LinearMap.range (pairMap28 D.point l)

theorem radialAt (v : Labels n h d D.m D.s D.base) :
    Radial25 D.point (D.R v)=outer52 (D.rowsAt v) (D.colsAt v) := by
  change outer52 (D.rowsAt (D.R.symm (D.R v))) (D.colsAt (D.R.symm (D.R v)))=_
  rw [Equiv.symm_apply_apply]

theorem radial_cell (v : Labels n h d D.m D.s D.base) :
    outer52 (D.rowsAt v) (D.colsAt v) ∈ D.Z := by
  rw [← D.radialAt]
  exact Submodule.subset_span (Set.mem_range_self (D.R v))

theorem tangent_left (v : Labels n h d D.m D.s D.base) (x : Fin a → ℂ) :
    outer52 x (D.colsAt v) ∈ D.T (D.R v) := by
  refine ⟨(x,0),?_⟩
  funext l i
  simp [pairMap28,point,outer52]

theorem tangent_right (v : Labels n h d D.m D.s D.base) (y : Fin b → ℂ) :
    outer52 (D.rowsAt v) y ∈ D.T (D.R v) := by
  refine ⟨(0,y),?_⟩
  funext l i
  simp [pairMap28,point,outer52]

theorem selected_x (i : Scalar n h) :
    D.rowsAt (.inl (i,.inl (.inl i.1)))=D.selectX i := by
  simp [rowsAt,scalarX,mu,selectX,p]

theorem selected_left (i : Scalar n h) (l : Fin a) :
    dot58 l (D.scalar i) ∈ D.T (D.selected i) :=
  D.tangent_left (.inl (i,.inl (.inl i.1))) (atom52 l)

theorem selected_right (i : Scalar n h) (y : Fin b → ℂ) :
    outer52 (D.selectX i) y ∈ D.T (D.selected i) := by
  rw [← D.selected_x]
  exact D.tangent_right _ _

#print axioms radial_cell
#print axioms selected_left
#print axioms selected_right
end Chain58
end
end RectangularH3.FortyEight

/-! A sparse linear quotient with one shared endpoint for each chain. -/
namespace RectangularH3.FortyEight
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ}

abbrev Q58 (b d : ℕ) := (Fin b → ℂ) × (Fin d → ℂ)
def inY58 (b d : ℕ) : (Fin b → ℂ) →ₗ[ℂ] Q58 b d := LinearMap.inl _ _ _
def inD58 (b d : ℕ) : (Fin d → ℂ) →ₗ[ℂ] Q58 b d := LinearMap.inr _ _ _
abbrev y58 (d : ℕ) (j : Fin b) : Q58 b d := inY58 b d (atom52 j)
abbrev end58 (b : ℕ) (l : Fin d) : Q58 b d := inD58 b d (atom52 l)

theorem split58 (x : Q58 b d) : inY58 b d x.1 + inD58 b d x.2=x := by
  change (x.1,(0 : Fin d → ℂ)) + ((0 : Fin b → ℂ),x.2) = x
  simp

theorem q_basis58 {U : Type} [AddCommGroup U] [Module ℂ U]
    (f : Q58 b d →ₗ[ℂ] U) (he : ∀ j, f (y58 d j)=0) (hp : ∀ l, f (end58 b l)=0) :
    f = 0 := by
  have h₁ : f.comp (inY58 b d)=0 := atom_ext58 _ _ he
  have h₂ : f.comp (inD58 b d)=0 := atom_ext58 _ _ hp
  apply LinearMap.ext
  intro x
  rw [← split58 x,map_add,← LinearMap.comp_apply,← LinearMap.comp_apply f (inD58 b d),h₁,h₂]
  simp

namespace Chain58
variable (D : Chain58 a b r d n h)

abbrev cy (l : Fin d) (j : Fin (h+2)) := y58 d (D.cell l j)
def shiftB (g : Fin n) (l : Fin d) (j : Fin (h+2)) : Q58 b d :=
  Fin.lastCases (motive:=fun _ => Q58 b d) (end58 b l)
    (fun t => theta58 g • D.cy l t.castSucc + D.cy l t.succ) j

theorem B_next (g : Fin n) (l : Fin d) (j : Fin (h+1)) :
    D.shiftB g l j.castSucc = theta58 g • D.cy l j.castSucc + D.cy l j.succ := by
  simp only [shiftB,Fin.lastCases_castSucc]
theorem B_last (g : Fin n) (l : Fin d) :
    D.shiftB g l (Fin.last (h+1)) = end58 b l := by simp only [shiftB,Fin.lastCases_last]

def C (g : Fin n) (l : Fin d) (j : Fin (h+2)) : Q58 b d :=
  (j.val : ℂ) • D.cy l j + (j.val : ℂ) • (D.shiftB g l j - theta58 g • D.cy l j)

def localCell (t : Rows n D.m) : Cols n h d D.s → Q58 b d :=
  Sum.elim (fun i => D.mu i t • y58 d (D.scalar i))
    (Sum.elim (fun v => Sum.elim
      (Sum.elim (fun g => D.shiftB g v.1 v.2) (fun g => D.C g v.1 v.2))
      (fun _ => 0) t) (fun _ => 0))

def atCell (i : Fin a) (j : Fin b) : Q58 b d :=
  (D.A.symm i).elim (y58 d j) (fun t => D.localCell t (D.B.symm j))

def F : Pair31 a b →ₗ[ℂ] Q58 b d := table58 D.atCell

theorem F_zero (j : Fin b) : D.F (dot58 D.zero j)=y58 d j := by
  simp [F,table_dot58,atCell,zero]

theorem F_zero_row (v : Fin b → ℂ) : D.F (outer52 (atom52 D.zero) v) = inY58 b d v :=
  LinearMap.congr_fun (atom_ext58 (D.F.comp (outer52 (atom52 D.zero)))
    (inY58 b d) D.F_zero) v

theorem F_cell (t : Rows n D.m) (v : Cols n h d D.s) :
    D.F (dot58 (D.row t) (D.B v))= D.localCell t v := by
  simp [F,table_dot58,atCell,row]

theorem F_scalar (i : Scalar n h) (t : Rows n D.m) :
    D.F (dot58 (D.row t) (D.scalar i))=D.mu i t • y58 d (D.scalar i) :=
  D.F_cell t (.inl i)

theorem F_spare (v : Fin D.s) (t : Rows n D.m) :
    D.F (dot58 (D.row t) (D.spare v))=0 := D.F_cell t (.inr (.inr v))

theorem F_p (g : Fin n) (l : Fin d) (j : Fin (h+2)) :
    D.F (dot58 (D.p g) (D.cell l j)) = D.shiftB g l j :=
  D.F_cell (.inl (.inl g)) (.inr (.inl (l,j)))
theorem F_q (g : Fin n) (l : Fin d) (j : Fin (h+2)) :
    D.F (dot58 (D.q g) (D.cell l j)) = D.C g l j :=
  D.F_cell (.inl (.inr g)) (.inr (.inl (l,j)))
theorem F_aux (t : Fin D.m) (l : Fin d) (j : Fin (h+2)) :
    D.F (dot58 (D.aux t) (D.cell l j)) = 0 := D.F_cell (.inr t) (.inr (.inl (l,j)))

def Frow (x : Fin a → ℂ) := D.F.comp (outer52 x)

theorem Frow_sub (x y : Fin a → ℂ) (v : Fin b → ℂ) :
    D.Frow (x-y) v=D.Frow x v-D.Frow y v := by
  simp only [Frow,LinearMap.comp_apply,outer_sub58,map_sub]
theorem Frow_scale (c : ℂ) (x : Fin a → ℂ) (v : Fin b → ℂ) :
    D.Frow (c • x) v=c • D.Frow x v := by
  simp only [Frow,LinearMap.comp_apply,outer_scale58,map_smul]
theorem Frow_select (i : Scalar n h) (v : Fin b → ℂ) :
    D.Frow (D.selectX i) v =
      D.Frow (atom52 (D.p i.1)) v - lam58 i • inY58 b d v := by
  rw [selectX,Frow_sub,Frow_scale,show D.Frow (atom52 D.zero) v = _ from D.F_zero_row v]

#print axioms F_scalar
#print axioms Frow_select
end Chain58
end
end RectangularH3.FortyEight
