import WidthGridStep1140
namespace RectangularH3.WidthStep
open RectangularH3
/-- The consecutive 2r endpoints modulo a, paired two at a time. -/
def leftEdge1140 {a r : ℕ} (ha : 0<a) (e : Fin r) : Fin a :=
  ⟨(2*e.val)%a,Nat.mod_lt _ ha⟩
def rightEdge1140 {a r : ℕ} (ha : 0<a) (e : Fin r) : Fin a :=
  ⟨(2*e.val+1)%a,Nat.mod_lt _ ha⟩

theorem balanced_edge_distinct1140 {a r : ℕ} (ha : 2≤a) (e : Fin r) :
    leftEdge1140 (by omega : 0<a) e≠rightEdge1140 (by omega : 0<a) e := by
  intro h
  have he := congrArg Fin.val h
  change (2*e.val)%a=(2*e.val+1)%a at he
  have hd := Nat.div_add_mod (2*e.val) a
  have hd' := Nat.div_add_mod (2*e.val+1) a
  have hQ : (2*e.val)/a ≤ (2*e.val+1)/a := Nat.div_le_div_right (by omega)
  rcases eq_or_lt_of_le hQ with hQ|hQ
  · rw [hQ,he] at hd
    omega
  · have hmul := Nat.mul_le_mul_left a (show (2*e.val)/a+1≤(2*e.val+1)/a by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    omega

/-- Each row occurs at least floor(2r/a) times in the actual edge list:
the jth occurrence has endpoint j*a+i and its actual edge label is
floor((j*a+i)/2). No incidence is reused. -/
theorem balanced_edge_degree1140 {a r : ℕ} (ha : 2≤a) (i : Fin a) :
    2*r/a ≤ Fintype.card {e : Fin r //
      i=leftEdge1140 (by omega : 0<a) e∨i=rightEdge1140 (by omega : 0<a) e} := by
  classical
  let f (j : Fin (2*r/a)) : ℕ := j.val*a+i.val
  have hF (j : Fin (2*r/a)) : f j<2*r := by
    have hJ := Nat.mul_le_mul_right a (show j.val+1≤2*r/a by have:=j.isLt;omega)
    rw [Nat.add_mul,Nat.one_mul] at hJ
    have hK := Nat.div_mul_le_self (2*r) a
    have hi:=i.isLt
    dsimp[f]
    omega
  let e (j : Fin (2*r/a)) : Fin r := ⟨f j/2, by have:=hF j;omega⟩
  have hmod (j : Fin (2*r/a)) : f j%a=i.val := by
    unfold f
    rw [Nat.mul_comm j.val a,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  have hInc (j : Fin (2*r/a)) :
      i=leftEdge1140 (by omega : 0<a) (e j)∨i=rightEdge1140 (by omega : 0<a) (e j) := by
    have h := Nat.div_add_mod (f j) 2
    have h' := Nat.mod_lt (f j) (by decide : 0<2)
    rcases (show f j%2=0∨f j%2=1 by omega) with h0|h1
    · left
      apply Fin.ext
      change i.val=(2*(f j/2))%a
      rw [show 2*(f j/2)=f j by omega,hmod]
    · right
      apply Fin.ext
      change i.val=(2*(f j/2)+1)%a
      rw [show 2*(f j/2)+1=f j by omega,hmod]
  let emb : Fin (2*r/a) ↪ {e : Fin r //
      i=leftEdge1140 (by omega : 0<a) e∨i=rightEdge1140 (by omega : 0<a) e} :=
    ⟨fun j=>⟨e j,hInc j⟩,by
      intro j k h
      have he := congrArg (fun x => x.val.val) h
      change f j/2=f k/2 at he
      apply Fin.ext
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hj|hk
      · have hh := Nat.mul_le_mul_right a (show j.val+1≤k.val by omega)
        rw [Nat.add_mul,Nat.one_mul] at hh
        dsimp[f] at he
        omega
      · have hh := Nat.mul_le_mul_right a (show k.val+1≤j.val by omega)
        rw [Nat.add_mul,Nat.one_mul] at hh
        dsimp[f] at he
        omega⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding emb

/-- All nonexceptional degree budgets of V24 §5.4 have the genuine
corner/strip construction. The low-row one-extra-direction branch of
§5.5 is deliberately not inferred from this theorem. -/
theorem width_step_margin1140 {a b c r : ℕ}
    (ha : 4≤a) (hbc : b≤c) (hc : c≤b+a-2)
    (hmargin : b+c-2*(2*r/a)≤a-2)
    (old : GridSpan a b c r) :
    GridSpan a (b+2) (c+2) (r+a) := by
  let f : Fin r→Fin a := leftEdge1140 (by omega)
  let g : Fin r→Fin a := rightEdge1140 (by omega)
  have hD (i : Fin a) :
      b-Fintype.card {e // i=f e∨i=g e}+
        (c-Fintype.card {e // i=f e∨i=g e})+1≤a-1 := by
    have hd : 2*r/a≤Fintype.card {e // i=f e∨i=g e} := balanced_edge_degree1140 (by omega) i
    let d:=Fintype.card {e // i=f e∨i=g e}
    change 2*r/a≤d at hd
    change b-d+(c-d)+1≤a-1
    by_cases h : 2*r/a≤b <;> omega
  exact grid_step_of_edges1140 old f g (balanced_edge_distinct1140 (by omega)) hD

#print axioms balanced_edge_distinct1140
#print axioms balanced_edge_degree1140
#print axioms width_step_margin1140
end RectangularH3.WidthStep
