import WideFull33
import WideSchedule33
import Mathlib.Tactic.Ring

/-! Visible-node detection. The t-th Y-arm detects b distinct coordinates
of the quotient, even though its output lies in the same ambient B axis. -/
namespace RectangularH3.Wide29.Poles
open scoped BigOperators
noncomputable section

variable {b m c y : ℕ}

def mainNodes (b m : ℕ) : Fin b ↪ Nodes b m := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
def poles (b m : ℕ) : Fin m ↪ Nodes b m := ⟨Sum.inr,fun _ _ => Sum.inr.inj⟩
@[simp] theorem main_apply (b m : ℕ) (j : Fin b) : mainNodes b m j=.inl j := rfl
@[simp] theorem pole_apply (b m : ℕ) (s : Fin m) : poles b m s=.inr s := rfl

def origin (hb : 0<b) : Fin b := ⟨0,hb⟩
def phases (t : Fin y) (k : Fin c) : ℂ := (t.val:ℂ)^k.val

theorem selectors (hb : 0<b) {V : Nodes b m → Fin (m+1) → ℂ} (hv : Full V) (y : ℕ) :
    ∃ x : Fin y → Fin (m+1) → ℂ, ∀ t : Fin y,
      (∀ s : Fin m, ∑ r,V (window m hb t.val (.inr s)) r*x t r=0) ∧
      (∀ j : Fin b, ∑ r,V (window m hb t.val (.inl j)) r*x t r≠0) := by
  have H (t : Fin y) :
      ∃ x : Fin (m+1) → ℂ,
      (∀ s : Fin m, ∑ r,V (window m hb t.val (.inr s)) r*x r=0) ∧
      (∀ j : Fin b, ∑ r,V (window m hb t.val (.inl j)) r*x r≠0) := by
    let E := window m hb t.val
    let P := (poles b m).trans E.toEmbedding
    have hne (s : Fin m) (j : Fin b) : P s≠E (.inl j) := by
      intro he
      have := E.injective (show E (.inr s)=E (.inl j) from he)
      cases this
    obtain ⟨x,hx,hy⟩ := hv.separator P (E (.inl (origin hb))) (fun s => hne s _)
    exact ⟨x,hx,fun j => hy _ (fun s => hne s j)⟩
  exact Classical.axiomOfChoice H

def decode (V : Nodes b m → Fin (m+1) → ℂ) (W : Nodes b m → Fin b → ℂ)
    (f : Nodes b m → Fin c → ℂ) (i : Fin (m+1)) (j : Fin b) (k : Fin c) :=
  ∑ u : Nodes b m, f u k * V u i * W u j

theorem commute (V : Nodes b m → Fin (m+1) → ℂ) (W : Nodes b m → Fin b → ℂ)
    (f : Nodes b m → Fin c → ℂ) (v : Fin (m+1) → ℂ) (z : Fin c → ℂ) (j : Fin b) :
    ∑ k, (∑ i,decode V W f i j k * v i) * z k =
      ∑ u, ((∑ k,f u k*z k)*(∑ i,V u i*v i))*W u j := by
  unfold decode
  simp only [Finset.sum_mul]
  calc
    _ = ∑ k, ∑ u, ∑ i, f u k*V u i*W u j*v i*z k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem detect (hb : 0<b) (hy : (b+m)*c≤b*y)
    {V : Nodes b m → Fin (m+1) → ℂ} {W : Nodes b m → Fin b → ℂ}
    (hv : Full V) (hw : Full W) :
    ∃ x : Fin y → Fin (m+1) → ℂ, ∀ f : Nodes b m → Fin c → ℂ,
      (∀ (t : Fin y) (j : Fin b), ∑ k, (∑ i,decode V W f i j k*x t i)*phases t k=0) →
      ∀ r k, f r k=0 := by
  obtain ⟨x,hx⟩ := selectors hb hv y
  refine ⟨x,?_⟩
  intro f h
  have vis (t : Fin y) (l : Fin b) :
      ∑ k,f (window m hb t.val (.inl l)) k*phases t k=0 := by
    let E := window m hb t.val
    let α := fun u => (∑ k,f u k*phases t k)*(∑ i,V u i*x t i)
    have hs (j : Fin b) : ∑ i : Fin b, α (E (.inl i))*W (E (.inl i)) j=0 := by
      have J := h t j
      rw [commute] at J
      change ∑ u,α u*W u j=0 at J
      rw [← Equiv.sum_comp E (fun u => α u*W u j), Fintype.sum_sum_type] at J
      have hz : ∑ s : Fin m,α (E (.inr s))*W (E (.inr s)) j=0 := by
        apply Finset.sum_eq_zero
        intro s _
        simp only [α,E,(hx t).1,mul_zero,zero_mul]
      rwa [hz,add_zero] at J
    have ha := hw.detect ((mainNodes b m).trans E.toEmbedding)
      (fun i => α (E (.inl i))) hs
    have h₀ : α (E (.inl l))=0 := congrFun ha l
    exact (mul_eq_zero.mp h₀).resolve_right ((hx t).2 l)
  intro r k
  obtain ⟨L,hl⟩ := schedule hb hy r
  have hp : Function.Injective (fun i : Fin c => ((L i).val:ℂ)) := by
    intro i j e
    apply L.injective
    apply Fin.ext
    change ((L i).val:ℂ) = ((L j).val:ℂ) at e
    exact_mod_cast e
  have ht (i : Fin c) : ∑ u,f r u*((L i).val:ℂ)^u.val=0 := by
    obtain ⟨j,hj⟩ := hl i
    have H := vis (L i) j
    rw [hj] at H
    exact H
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hp ht) k

#print axioms selectors
#print axioms commute
#print axioms detect
end
end RectangularH3.Wide29.Poles
