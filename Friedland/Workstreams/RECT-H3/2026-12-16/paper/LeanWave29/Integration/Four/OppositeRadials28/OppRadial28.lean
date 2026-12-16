import OppLocked28
import OppTests28

/-! Lift a projected separating family to an honest annihilator of
opposite radial rows, without changing any of its fixed sample data. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {k l s m J : ℕ} {P : Type*} [Fintype P]

def combine (q : Fin k → P → ℂ) (v : Fin k → ℂ) : P → ℂ := fun p => ∑ j, q j p*v j

theorem read_combine (y : P → ℂ) (q : Fin k → P → ℂ) (v : Fin k → ℂ) :
    read y (combine q v) = ∑ j, read y (q j)*v j := by
  simp only [read,combine,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem read_sub (y f g : P → ℂ) : read y (f-g) = read y f-read y g := by
  simp only [read,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem read_column (Q : Projection P k) (y : P → ℂ) (x : ℂ) (j : Fin k) :
    read y (column Q x j) = read y (Q 0 j)+x*read y (Q 1 j) := by
  simp only [read,column,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm])

theorem read_both (Q : Projection P k) (y : P → ℂ) (x : ℂ) (v : Fin k → ℂ)
    (h : ∀ j, read y (column Q x j)=0) :
    read y (combine (Q 0) v) + x*read y (combine (Q 1) v) = 0 := by
  rw [read_combine,read_combine,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [←mul_assoc,←add_mul,←read_column,h,zero_mul]

variable (t : Fin m → ℂ)
def Presents (Q : Projection P k) (Y : Fin m → P → ℂ) : Prop :=
  ∀ f g : P → ℂ, (∀ i, read (Y i) f+t i*read (Y i) g=0) ↔
    ∃ v, f=combine (Q 0) v ∧ g=combine (Q 1) v

theorem realize (π : Fin k → P) (q : Vars P k → ℂ) (Y : Fin m → P → ℂ)
    (hk : Locked t π (liftY t π Y q))
    (hp : Function.Surjective ((pivotMat π).map (eval q)).mulVec) :
    Presents t (project q) (liftY t π Y q) := by
  let Q := project q
  let Z := liftY t π Y q
  have ha (i : Fin m) (v : Fin k → ℂ) :
      read (Z i) (combine (Q 0) v)+t i*read (Z i) (combine (Q 1) v)=0 :=
    read_both Q (Z i) (t i) v (lift_ann π Q (t i) (Y i))
  intro f g
  constructor
  · intro h
    obtain ⟨v,hv⟩ := hp (f ∘ π)
    have hf (j : Fin k) : (f-combine (Q 0) v) (π j)=0 := by
      apply sub_eq_zero.mpr
      simpa only [Q,combine,project,pivotMat,Matrix.mulVec,dotProduct,Matrix.map_apply,
        Matrix.of_apply,eval_X,Function.comp_apply] using (congrFun hv j).symm
    have hz (i : Fin m) :
        read (Z i) (f-combine (Q 0) v)+t i*read (Z i) (g-combine (Q 1) v)=0 := by
      rw [read_sub,read_sub,mul_sub,sub_add_sub_comm,ha,h,sub_zero]
    have hw := hk _ _ hf hz
    exact ⟨v,sub_eq_zero.mp hw.1,sub_eq_zero.mp hw.2⟩
  · rintro ⟨v,rfl,rfl⟩ i
    exact ha i v

theorem exists_realization (s : ℕ) (hb : Fintype.card P=k+1+s) (hm : m=k+2+2*s)
    (hi : Function.Injective t) (z : Fin m → Fin l → ℂ) (y : Fin m → P → ℂ)
    (w : Fin J → Fin m → ℂ) (u : ℕ)
    (Q : Projection P k) (hs : Separate t z y w u Q) :
    ∃ (Q' : Projection P k) (Y : Fin m → P → ℂ),
      Separate t z y w u Q' ∧ Presents t Q' Y := by
  let e : Middle k s ≃ P := Fintype.equivOfCardEq (by simp [Middle,hb])
  let d : Labels k s ≃ Fin m := Fintype.equivOfCardEq (by simp [Labels,hm])
  obtain ⟨q,h,hl,hp⟩ :=
    ((separated_open t z y w u Q hs).and ((locked_open t e d hi).and (pivot_open e))).nonempty
  exact ⟨project q,_,h,realize t _ q _ hl hp⟩

#print axioms realize
#print axioms exists_realization
end
end RectangularH3.Four.Bins.Shape.Opposite
