import CriticalLiftG59
import ShortBoundedWidth
import SmallSeedArithmetic
import MatchingCovers
import PencilWideGate

/-!
A short width asks only for a seed on its *own* critical plateau.
An earlier unresolved key in the same parity/gap class is irrelevant
when the active plateau already has a genuine construction.
-/
namespace RectangularH3.SubmissionWave21
open ShortPlateau

def widthBase (a b : ℕ) := a+(b-a)%2
def widthIndex (a b : ℕ) := (b-a)/2

def offsetAt (a b u : ℕ) := expected a b (b+u)-a*widthIndex a b

def activeStart (a b u : ℕ) := exactStart a u (widthBase a b) (offsetAt a b u)

theorem active_first_tick {a b u : ℕ} (ha : a≤b) (hg : u+2<a) :
    let e := widthBase a b
    let k := widthIndex a b
    let t := offsetAt a b u
    let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
    activeStart a b u = e+2*j ∧ a≤e ∧ b=e+2*k ∧ j≤k ∧
      ∀ i, j ≤ i → i ≤ k → expected a (e+2*i) (e+2*i+u) = t+a*i := by
  dsimp only
  let e := widthBase a b
  let k := widthIndex a b
  have he : a≤e := Nat.le_add_right _ _
  have hb : b=e+2*k := by unfold e k widthBase widthIndex; omega
  obtain ⟨t,_,_,hj,hR⟩ := direct_seed (e:=e) (k:=k) hg he
  have ht : offsetAt a b u=t := by
    have hK := hR k hj le_rfl
    unfold offsetAt
    rw [← hb] at hK
    rw [hK]
    exact Nat.add_sub_cancel _ _
  change activeStart a b u = e+2*firstTick _ _ (slope a e u (offsetAt a b u)).toNat ∧ _
  refine ⟨rfl,he,hb,?_⟩
  rw [ht]
  exact ⟨hj,hR⟩

/-- The dimension-only route to a genuine terminal seed. -/
theorem grid_of_active_seed {a b u : ℕ} (ha : 4≤a) (hb : a≤b)
    (hu : 0<u) (hg : u+2<a)
    (seed : let v := activeStart a b u
      GridSpan a v (v+u) (expected a v (v+u))) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  let e := widthBase a b
  let k := widthIndex a b
  let t := offsetAt a b u
  let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
  have h := active_first_tick hb hg
  change activeStart a b u=e+2*j ∧ a≤e ∧ b=e+2*k ∧ j≤k ∧
    (∀ i, j ≤ i → i ≤ k → expected a (e+2*i) (e+2*i+u)=t+a*i) at h
  obtain ⟨hv,he,hei,hjk,hR⟩ := h
  change GridSpan a (activeStart a b u) (activeStart a b u+u) _ at seed
  rw [hv] at seed
  have hLift (m : ℕ) (hm : j+m≤k) : SpanAt a (e+2*(j+m)) (e+2*(j+m)+u) := by
    induction m with
    | zero => simpa using G59.complex_of_grid seed
    | succ m ih =>
      have hm' : j+m≤k := by omega
      have hNext : e+2*(j+(m+1))=e+2*(j+m)+2 := by omega
      have hstep : expected a (e+2*(j+(m+1))) (e+2*(j+(m+1))+u) =
          expected a (e+2*(j+m)) (e+2*(j+m)+u)+a := by
        rw [hR (j+(m+1)) (by omega) (by omega),hR (j+m) (by omega) hm',
          show j+(m+1)=j+m+1 by omega,Nat.mul_add,Nat.mul_one]
        omega
      unfold SpanAt
      rw [hstep,hNext,show e+2*(j+m)+2+u=e+2*(j+m)+u+2 by omega]
      exact G59.short_width_two ha (by omega) (by omega) (by omega) (ih hm')
  have h := hLift (k-j) (by omega)
  rw [show j+(k-j)=k by omega,←hei] at h
  exact grid_of_complex h

theorem active_start_bounds {a b u : ℕ} (ha : a≤b) (hg : u+2<a) :
    a≤activeStart a b u ∧ activeStart a b u≤b ∧ activeStart a b u%2=b%2 := by
  obtain ⟨hv,he,hb,hj,_⟩ := active_first_tick ha hg
  rw [hv]
  omega

/-- Covers instead of asking all smaller widths. Includes simultaneous
pencil slices along any even axis, not just largest-axis pencils. -/
def ActiveCovered (a b u : ℕ) : Prop :=
  let v := activeStart a b u
  Boundary.Matching.Covers a v (v+u) ∨ ShortPencil.Wide.Certified a v (v+u)

instance (a b u : ℕ) : Decidable (ActiveCovered a b u) := by
  unfold ActiveCovered Boundary.Matching.Covers Boundary.Matching.Gate
  infer_instance

theorem grid_of_active_covered {a b u : ℕ} (ha : 4≤a) (hb : a≤b)
    (hu : 0<u) (hg : u+2<a) (h : ActiveCovered a b u) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  apply grid_of_active_seed ha hb hu hg
  rcases h with h|h
  · exact Boundary.Matching.grid_of_cover
      (short_strict_of_gap ha (active_start_bounds hb hg).1 hu hg) h
  · exact ShortPencil.Wide.certified_grid h


/-- This later plateau is already unconditional although the soluble key
at width 60 is not itself the target and earlier width keys may be open. -/
theorem example_11_64_67 : GridSpan 11 64 67 337 :=
  grid_of_active_covered (a:=11) (b:=64) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms example_11_64_67

#print axioms active_first_tick
#print axioms grid_of_active_seed
#print axioms active_start_bounds
#print axioms grid_of_active_covered
end RectangularH3.SubmissionWave21
