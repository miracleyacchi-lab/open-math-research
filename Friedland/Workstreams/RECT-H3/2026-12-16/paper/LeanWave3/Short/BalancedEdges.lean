import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic

/-!
# Balanced, loopless multigraph for the G59 short-axis lift

There are r labelled edges. Their ordered endpoints read the first 2r entries
of the cyclic list of a vertices. There are no loops even across wraparound.
The multiplicity of vertex i is the exact quotient plus the remainder bit.
No search for a graph or numerical verification is needed.
-/

namespace RectangularH3.ShortEdges

def vertex (a : Nat) (ha : 0 < a) (j : Nat) : Fin a :=
  ⟨j % a, Nat.mod_lt _ ha⟩

def edge (a r : Nat) (ha : 0 < a) (e : Fin r) (s : Bool) : Fin a :=
  vertex a ha (2*e.val + if s then 1 else 0)

theorem edge_loopless {a r : Nat} (ha : 2 ≤ a) (e : Fin r) :
    edge a r (by omega) e false ≠ edge a r (by omega) e true := by
  intro eq
  have h := congrArg Fin.val eq
  change (2*e.val+0)%a = (2*e.val+1)%a at h
  rw [Nat.add_zero] at h
  rw [Nat.add_mod (2*e.val) 1 a, Nat.mod_eq_of_lt (by omega : 1<a)] at h
  have hlt := Nat.mod_lt (2*e.val) (by omega : 0<a)
  by_cases hb : (2*e.val)%a+1<a
  · rw [Nat.mod_eq_of_lt hb] at h
    omega
  · have hq : (2*e.val)%a+1=a := by omega
    rw [hq,Nat.mod_self] at h
    omega

def width (a n : Nat) (i : Fin a) : Nat :=
  n/a + if i.val < n%a then 1 else 0

theorem multiple_bound {a n : Nat} (i : Fin a) (d : Nat) :
    a*d+i.val < n ↔ d < width a n i := by
  have hs : a*(n/a) + n%a = n := Nat.div_add_mod _ _
  have hm : n%a<a := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
  by_cases hdn : d < n/a
  · have h : a*(d+1) ≤ a*(n/a) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    unfold width
    omega
  by_cases heq : d = n/a
  · subst d
    unfold width
    split <;> omega
  · have h : a*((n/a)+1) ≤ a*d := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    unfold width
    split <;> omega

/-- An exact bijection, not a bound on the count of incident labels. -/
def cyclicFibreEquiv {a n : Nat} (i : Fin a) :
    {q : Fin n // q.val % a = i.val} ≃ Fin (width a n i) where
  toFun q := ⟨q.val.val / a, (multiple_bound i _).1 (by
    have hq : a*(q.val.val/a)+i.val = q.val.val :=
      (congrArg (fun m => a*(q.val.val/a)+m) q.property).symm.trans (Nat.div_add_mod _ _)
    exact lt_of_eq_of_lt hq q.val.isLt)⟩
  invFun d := ⟨⟨a*d.val+i.val, (multiple_bound i d.val).2 d.isLt⟩, by
    change (a*d.val+i.val)%a=i.val
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt i.isLt]⟩
  left_inv q := by
    apply Subtype.ext
    apply Fin.ext
    change a*(q.val.val/a)+i.val = q.val.val
    exact (congrArg (fun m => a*(q.val.val/a)+m) q.property).symm.trans (Nat.div_add_mod _ _)
  right_inv d := by
    apply Fin.ext
    change (a*d.val+i.val)/a=d.val
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt),
      Nat.div_eq_of_lt i.isLt, Nat.add_zero]

theorem balanced_endpoint_count {a n : Nat} (i : Fin a) :
    Fintype.card {q : Fin n // q.val % a = i.val} = width a n i := by
  simpa using Fintype.card_congr (cyclicFibreEquiv (n:=n) i)

def readEdge {r : Nat} (e : Fin r × Bool) : Fin (2*r) :=
  ⟨2*e.1.val + if e.2 then 1 else 0, by split <;> have := e.1.isLt <;> omega⟩

theorem readEdge_injective {r : Nat} : Function.Injective (readEdge (r:=r)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have h := congrArg Fin.val h
  change 2*i.val+(if x then 1 else 0)=2*j.val+(if y then 1 else 0) at h
  have hi : i=j := by apply Fin.ext; cases x <;> cases y <;> simp at h <;> omega
  subst j
  have hxy : x=y := by cases x <;> cases y <;> simp_all
  exact Prod.ext rfl hxy

theorem readEdge_surjective {r : Nat} : Function.Surjective (readEdge (r:=r)) := by
  intro q
  refine ⟨(⟨q.val/2,by have := q.isLt; omega⟩,q.val%2=1),?_⟩
  apply Fin.ext
  simp only [readEdge, decide_eq_true_eq]
  split <;> omega

noncomputable def vertexFibreEquiv {a r : Nat} (i : Fin a) :
    {p : Fin r × Bool // edge a r (Nat.zero_lt_of_lt i.isLt) p.1 p.2 = i}
      ≃ {q : Fin (2*r) // q.val % a = i.val} := by
  classical
  let f : Fin r × Bool ≃ Fin (2*r) :=
    Equiv.ofBijective readEdge ⟨readEdge_injective,readEdge_surjective⟩
  apply Equiv.subtypeEquiv f
  intro p
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    exact Fin.ext h

theorem balanced_edge_count {a r : Nat} (i : Fin a) :
    Fintype.card {p : Fin r × Bool //
      edge a r (Nat.zero_lt_of_lt i.isLt) p.1 p.2 = i} = width a (2*r) i := by
  rw [Fintype.card_congr (vertexFibreEquiv i), balanced_endpoint_count]

#print axioms edge_loopless
#print axioms balanced_edge_count

end RectangularH3.ShortEdges
