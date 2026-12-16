import FourDirections30
import Mathlib.Tactic.Abel

/-! Link any number of rows and columns in a single list. One exterior
product pays the at-most-four remaining scalar debts per packet. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Four
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {d f t : ℕ}

abbrev End (d f : ℕ) := Fin d ⊕ Fin f
abbrev Packet (d f : ℕ) := Fin ((d+f+3)/4)

def serial : End d f → ℕ
  | .inl i => i.val
  | .inr j => d+j.val

theorem serial_lt (i : End d f) : serial i < d+f := by
  rcases i with i|j
  all_goals
    simp only [serial]
    omega

theorem serial_inj : Function.Injective (serial (d:=d) (f:=f)) := by
  rintro (i|j) (u|v) h
  all_goals
    simp only [serial] at h
    first | (congr 1; apply Fin.ext; omega) | omega

def turnOf (i : End d f) : Fin 4 := ⟨serial i%4,by omega⟩
def packet (i : End d f) : Packet d f := ⟨serial i/4,by have := serial_lt i; omega⟩
def rowColor (f : ℕ) (i : Fin d) := turnOf (f:=f) (.inl i)
def colColor (d : ℕ) (j : Fin f) := turnOf (d:=d) (.inr j)
def rows (g : Packet d f) := Finset.univ.filter (fun i : Fin d => packet (f:=f) (.inl i)=g)
def cols (g : Packet d f) := Finset.univ.filter (fun j : Fin f => packet (d:=d) (.inr j)=g)
def members (g : Packet d f) := Finset.univ.filter (fun i : End d f => packet i=g)

omit [DecidableEq I] [DecidableEq J] in
theorem by_packet (S : Submodule ℂ (I × J × Fin 4 → ℂ))
    (p : Fin 4 ↪ Fin t) (R : End d f → (Fin 4 → ℂ) → I × J × Fin 4 → ℂ)
    (prepaid : ∀ i l, l≠turnOf i → R i (mark (p l)) ∈ S)
    (joint : ∀ (g : Packet d f) w, (∑ i ∈ members g, R i w) ∈ S) :
    ∀ i, R i (mark (p (turnOf i))) ∈ S := by
  intro i
  let D := members (packet i)
  have hi : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have extra : (∑ j ∈ D.erase i, R j (mark (p (turnOf i)))) ∈ S := by
    apply S.sum_mem
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    apply prepaid
    intro h
    have hc := congrArg Fin.val h
    have hg := congrArg Fin.val (Finset.mem_filter.mp hj).2
    simp only [turnOf,packet] at hc hg
    exact hne (serial_inj (by omega))
  apply (S.add_mem_iff_left extra).mp
  rw [Finset.add_sum_erase D (fun j => R j (mark (p (turnOf i)))) hi]
  exact joint _ _

def mixX (α : Fin 4 → I) (r : Fin d → I) (g : Packet d f) :=
  (∑ k, e (α k)) + ∑ i ∈ rows g, e (r i)
def mixY (β : Fin 4 → J) (s : Fin f → J) (g : Packet d f) :=
  (∑ k, e (β k)) + ∑ j ∈ cols g, e (s j)

def block (α : Fin 4 → I) (β : Fin 4 → J) (r : Fin d → I) (s : Fin f → J) :
    End d f → (Fin 4 → ℂ) → I × J × Fin 4 → ℂ
  | .inl i, w => ∑ k, cell (r i) (β k) w
  | .inr j, w => ∑ k, cell (α k) (s j) w

theorem expand {U V : Type*} (D : Finset U) (E : Finset V)
    (a : U → I) (b : V → J) (w : Fin 4 → ℂ) :
    ten (∑ u ∈ D, e (a u)) (∑ v ∈ E, e (b v)) w =
    ∑ u ∈ D, ∑ v ∈ E, cell (a u) (b v) w := by
  funext z
  simp only [cell,ten,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expansion (α : Fin 4 → I) (β : Fin 4 → J) (r : Fin d → I) (s : Fin f → J)
    (g : Packet d f) (w : Fin 4 → ℂ) :
    ten (mixX α r g) (mixY β s g) w =
      (∑ i ∈ members g, block α β r s i w) +
      ((∑ k, ∑ l, cell (α k) (β l) w) + ∑ i ∈ rows g, ∑ j ∈ cols g, cell (r i) (s j) w) := by
  have H : (∑ i ∈ members g, block α β r s i w) =
      (∑ i ∈ rows g, ∑ k, cell (r i) (β k) w) +
      (∑ k, ∑ j ∈ cols g, cell (α k) (s j) w) := by
    rw [Finset.sum_comm (s:=Finset.univ) (t:=cols g)]
    simp only [members,rows,cols,Finset.sum_filter,Fintype.sum_sum_type,block]
  rw [H,←expand,←expand,←expand,←expand]
  funext z
  simp only [ten,mixX,mixY,Pi.add_apply]
  ring

theorem mixed (S : Submodule ℂ (I × J × Fin 4 → ℂ)) (p : Fin 4 ↪ Fin t)
    (α : Fin 4 → I) (β : Fin 4 → J) (r : Fin d → I) (s : Fin f → J)
    (head : ∀ i j w, cell (α i) (β j) w ∈ S)
    (outer : ∀ i j w, cell (r i) (s j) w ∈ S)
    (preR : ∀ i l, l≠rowColor f i → (∑ k, cell (r i) (β k) (mark (p l))) ∈ S)
    (preC : ∀ j l, l≠colColor d j → (∑ k, cell (α k) (s j) (mark (p l))) ∈ S)
    (prod : ∀ (g : Packet d f) w, ten (mixX α r g) (mixY β s g) w ∈ S) :
    ∀ i, block α β r s i (mark (p (turnOf i))) ∈ S := by
  apply by_packet S p
  · rintro (i|j)
    · exact preR i
    · exact preC j
  · intro g w
    have H := prod g w
    rw [expansion] at H
    exact (S.add_mem_iff_left (S.add_mem
      (S.sum_mem (fun i _ => S.sum_mem (fun j _ => head i j w)))
      (S.sum_mem (fun i _ => S.sum_mem (fun j _ => outer i j w))))).mp H

#print axioms by_packet
#print axioms expansion
#print axioms mixed
end
end RectangularH3.ShortPencil.Steiner.Directed.Four
