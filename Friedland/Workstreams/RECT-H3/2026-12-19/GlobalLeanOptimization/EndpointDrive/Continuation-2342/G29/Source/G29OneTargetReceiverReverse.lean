import G29OneTargetPhysicalStage
import G29OneTargetCoordinateSurj
import G29OneTargetReverse
import G29OneTargetStart

namespace RectangularH3.G29OneTarget
open Matrix

abbrev CoordG (g : Fin 25) := Fin (ell g.val)
abbrev OldY (g : Fin 25) (s : Fin 23) := reverseOwner g s.castSucc
abbrev NewY (g : Fin 25) (s : Fin 23) := reverseOwner g s.succ

abbrev BudgetBefore (g : Fin 25) := Fin 24 → CoordG g → Nat
abbrev BudgetAdd (g : Fin 25) := Fin 23 → CoordG g → Nat
abbrev PlacedColumns (g : Fin 25) (n : BudgetBefore g) (s : Fin 24) :=
  ∀ v, Fin (n s v) → VecK g
abbrev NativeCoefPack (g : Fin 25) (m : BudgetAdd g) :=
  ∀ (s : Fin 23), FrameN (NewY g s) (OldY g s) → ∀ v, Fin (m s v) → CoefI (NewY g s) → ℂ

def PackageValid {g : Fin 25} {m : BudgetAdd g} (coef : NativeCoefPack g m) : Prop :=
  ∀ (s : Fin 23) (F : FrameF (NewY g s) (OldY g s))
     (N : FrameN (NewY g s) (OldY g s)),
    (∀ e : Fin (47-M (OldY g s).val) ↪ CoefI (NewY g s),
       Function.Injective (F.submatrix id e).mulVec) →
    Function.Injective N.mulVec → (∀ v, F.mulVec (N.mulVec v)=0) →
    ∀ a, LinearIndependent ℂ (coef s N a)

def PhysicalPlaceGood (g : Fin 25) (n : BudgetBefore g) (s : Fin 24)
    (Y : YBank (reverseOwner g s)) (V : PlacedColumns g n s) : Prop :=
  Function.Injective (columnMap Y) ∧
  Function.Surjective (fun w => nativeStartProjection g (columnMap Y w)) ∧
  ∀ a, LinearIndependent ℂ (V a)

def PhysicalPlaceStep (g : Fin 25) (n : BudgetBefore g) (m : BudgetAdd g)
    (hcount : ∀ s a, n s.castSucc a+m s a=n s.succ a)
    (coef : NativeCoefPack g m)
    (s : Fin 23)
    (Y0 : YBank (OldY g s)) (V0 : PlacedColumns g n s.castSucc)
    (Y1 : YBank (NewY g s)) (V1 : PlacedColumns g n s.succ) : Prop :=
  ∃ (F : FrameF (NewY g s) (OldY g s)) (N : FrameN (NewY g s) (OldY g s))
    (Q : (Fin 47 → ℂ) →ₗ[ℂ] (Fin (47-M (OldY g s).val) → ℂ)),
    Q.ker = Submodule.span ℂ (Set.range Y0) ∧
    (∀ x, Q (columnMap Y1 x) = F.mulVec x) ∧
    (∀ x, F.mulVec x=0 ↔ ∃ w, N.mulVec w=x) ∧
    Function.Injective N.mulVec ∧
    (∀ e : Fin (47-M (OldY g s).val) ↪ CoefI (NewY g s),
      Function.Injective (F.submatrix id e).mulVec) ∧
    ∀ a w, V1 a (Fin.cast (hcount s a) w) = Fin.append (V0 a)
      (fun v => nativeStartProjection g (columnMap Y1 (coef s N a v))) w

/-- Actually consumes the accepted reverse-owner recurrence and physical
donor step. At every stage the qn is the quotient of the single already
frozen physical next-owner bank. No occupied row is re-chosen. -/
theorem native_receiver_reverse2342 (g : Fin 25) (n : BudgetBefore g) (m : BudgetAdd g)
    (hzero : ∀ a, n 0 a=0) (hcap : ∀ s a, n s a≤K g.val)
    (hcount : ∀ s a, n s.castSucc a+m s a=n s.succ a)
    (coef : NativeCoefPack g m) (hv : PackageValid coef) :
    ∃ (Y : ∀ s, YBank (reverseOwner g s)) (V : ∀ s, PlacedColumns g n s),
      (∀ s, PhysicalPlaceGood g n s (Y s) (V s)) ∧
      (∀ s, PhysicalPlaceStep g n m hcount coef s
         (Y s.castSucc) (V s.castSucc) (Y s.succ) (V s.succ)) := by
  apply reverse_owner_chain (g := g) (S := YBank) (PlacedColumns g n)
    (PhysicalPlaceGood g n) (PhysicalPlaceStep g n m hcount coef)
  · let base : PlacedColumns g n 0 := fun a b => Fin.elim0 (Fin.cast (hzero a) b)
    have hj : reverseOwner g (0 : Fin 24) = previous_fin g := Fin.ext (reverse_starts_prev g)
    refine ⟨start_prev (reverseOwner g 0),base,start_prev_injective (reverseOwner g 0),?_,?_⟩
    · rw [hj]
      exact native_start_surj g
    · intro a
      have : IsEmpty (Fin (n 0 a)) := ⟨fun x => Fin.elim0 (Fin.cast (hzero a) x)⟩
      exact linearIndependent_empty_type
  · intro s Y V H
    obtain ⟨Y1,F,N,Q,hY,hPY,hQ,hF,hN,hiN,hfull,hloc⟩ :=
      choose_physical_g29_stage g (NewY g s) (OldY g s) (nativeStartProjection g)
        Y H.1 H.2.1 (n s.castSucc) (m s) V H.2.2
        (fun a => (hcount s a).le.trans (hcap s.succ a)) (coef s) (hv s)
    let V1 : PlacedColumns g n s.succ := fun a w => Fin.append (V a)
      (fun v => nativeStartProjection g (columnMap Y1 (coef s N a v))) (Fin.cast (hcount s a).symm w)
    refine ⟨Y1,V1,⟨hY,hPY,?_⟩,F,N,Q,hQ,hF,hN,hiN,hfull,?_⟩
    · intro a
      exact (hloc a).comp _ (fun _ _ h => Fin.ext (congrArg (fun x : Fin (n s.castSucc a+m s a) => x.val) h))
    · intro a w
      change Fin.append _ _ (Fin.cast (hcount s a).symm (Fin.cast (hcount s a) w)) = _
      simp

/-- Exact final coordinate assembly on the selected physical banks. Its
remaining input is the coefficient package read-back to the literal tail
columns; no new local-rank assumption is needed. -/
theorem native_receiver_final_coordinate2342 (g : Fin 25) (n : BudgetBefore g) (m : BudgetAdd g)
    (hzero : ∀ a, n 0 a=0) (hcap : ∀ s a, n s a≤K g.val)
    (hcount : ∀ s a, n s.castSucc a+m s a=n s.succ a)
    (hend : ∀ a, n (Fin.last 23) a=K g.val)
    (coef : NativeCoefPack g m) (hv : PackageValid coef) :
    ∃ (Y : ∀ s, YBank (reverseOwner g s)) (V : ∀ s, PlacedColumns g n s),
      (∀ s, PhysicalPlaceGood g n s (Y s) (V s)) ∧
      (∀ s, PhysicalPlaceStep g n m hcount coef s
         (Y s.castSucc) (V s.castSucc) (Y s.succ) (V s.succ)) ∧
      Function.Surjective
        (placedProducts (fun a j => V (Fin.last 23) a (Fin.cast (hend a).symm j))).mulVec := by
  obtain ⟨Y,V,hy,hs⟩ := native_receiver_reverse2342 g n m hzero hcap hcount coef hv
  refine ⟨Y,V,hy,hs,placed_products_surj _ fun a => ?_⟩
  exact ((hy (Fin.last 23)).2.2 a).comp _ (fun x y h =>
    Fin.ext (congrArg (fun v : Fin (n (Fin.last 23) a) => v.val) h))

#print axioms native_receiver_reverse2342
#print axioms native_receiver_final_coordinate2342
end RectangularH3.G29OneTarget
