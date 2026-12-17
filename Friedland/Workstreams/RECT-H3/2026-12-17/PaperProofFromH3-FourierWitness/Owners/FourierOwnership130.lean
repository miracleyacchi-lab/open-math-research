import Mathlib.Logic.Equiv.Fin.Basic

/-! Actual second-coordinate ownership for the nonintegral stationary
Fourier batch. Each list has its own injective placement; the short
construction puts all ordinary labels outside the base and extra range. -/
namespace RectangularH3.Fourier130

abbrev Owner (e s n : ℕ) := Fin e ⊕ Fin s ⊕ (Fin n × Fin e)

def fullCol {e s n b : ℕ} (heb : e ≤ b) (hse : s ≤ e) :
    Owner e s n → Fin b
  | .inl i => Fin.castLE heb i
  | .inr (.inl i) => Fin.castLE (hse.trans heb) i
  | .inr (.inr (_,i)) => Fin.castLE heb i

theorem full_per_list {e s n b : ℕ} (heb : e ≤ b) (hse : s ≤ e) :
    Function.Injective (fun i => fullCol (n := n) heb hse (.inl i)) ∧
    Function.Injective (fun i => fullCol (n := n) heb hse (.inr (.inl i))) ∧
    ∀ g : Fin n, Function.Injective (fun i => fullCol (n := n) heb hse (.inr (.inr (g,i)))) := by
  refine ⟨?_, ?_, fun g => ?_⟩ <;>
    intro i j h <;> exact Fin.ext (congrArg (fun i : Fin b => i.val) h)

def shortCol {e s n b : ℕ} (heb : e ≤ b) (hse : s ≤ e)
    (hwidth : e + n * e ≤ b) : Owner e s n → Fin b
  | .inl i => Fin.castLE heb i
  | .inr (.inl i) => Fin.castLE (hse.trans heb) i
  | .inr (.inr p) => (Fin.castLE hwidth) (Fin.natAdd e (finProdFinEquiv p))

theorem short_room {e q b : ℕ} (hq : 1 ≤ q) (h : q * e ≤ b) :
    e + (q-1) * e ≤ b := by
  have hq' : 1 + (q-1) = q := Nat.add_sub_cancel' hq
  calc
    e + (q-1)*e = (1+(q-1))*e := by rw [Nat.add_mul, Nat.one_mul]
    _ = q*e := by rw [hq']
    _ ≤ b := h

theorem short_per_list {e s n b : ℕ} (heb : e ≤ b) (hse : s ≤ e)
    (hwidth : e + n * e ≤ b) :
    Function.Injective (fun i => shortCol (n := n) heb hse hwidth (.inl i)) ∧
    Function.Injective (fun i => shortCol (n := n) heb hse hwidth (.inr (.inl i))) ∧
    Function.Injective (fun p => shortCol (n := n) heb hse hwidth (.inr (.inr p))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h; exact Fin.ext (congrArg (fun i : Fin b => i.val) h)
  · intro i j h; exact Fin.ext (congrArg (fun i : Fin b => i.val) h)
  · intro p q h
    apply finProdFinEquiv.injective
    apply Fin.ext
    have hv := congrArg (fun i : Fin b => i.val) h
    change e + (finProdFinEquiv p).val = e + (finProdFinEquiv q).val at hv
    exact Nat.add_left_cancel hv

theorem short_main_lt {e s n b : ℕ} (heb : e ≤ b) (hse : s ≤ e)
    (hwidth : e + n * e ≤ b) :
    (∀ i, (shortCol (n := n) heb hse hwidth (.inl i)).val < e) ∧
    (∀ i, (shortCol (n := n) heb hse hwidth (.inr (.inl i))).val < e) := by
  exact ⟨fun i => i.isLt, fun i => i.isLt.trans_le hse⟩

theorem short_ordinary_ge {e s n b : ℕ} (heb : e ≤ b) (hse : s ≤ e)
    (hwidth : e + n * e ≤ b) (p : Fin n × Fin e) :
    e ≤ (shortCol heb hse hwidth (.inr (.inr p))).val := by
  change e ≤ e + (finProdFinEquiv p).val
  omega

#print axioms full_per_list
#print axioms short_per_list
#print axioms short_main_lt
#print axioms short_ordinary_ge
end RectangularH3.Fourier130
