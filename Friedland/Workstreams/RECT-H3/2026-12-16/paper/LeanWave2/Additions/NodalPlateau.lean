import NodalAssembly
import BoundaryPlateau

/-! The entire penultimate plateau including equal first two axes. -/
namespace RectangularH3.Nodal

variable {a b c : ℕ}

theorem square_budget {m d : ℕ} (hr : c+d = m*m) (hp : c ≤ d*(m+m)) :
    c ≤ d*(m+m-1) := by
  have hm : m ≤ d+d := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right m (show d+d+1 ≤ m by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at h1
    rw [Nat.mul_add] at hp
    omega
  have h2 := Nat.mul_le_mul_right m hm
  rw [Nat.add_mul] at h2
  rw [Nat.mul_sub,Nat.mul_add,Nat.mul_one]
  omega

theorem penultimate_span (h : Strict a b c)
    (hE : deficit a b c = L a b + 1) : SpanAt a b c := by
  have ha := h.first
  have hb := h.ordered₁
  have hc := h.upper
  have hs := Boundary.product_split ha hb
  unfold deficit at hE
  have hr : expected a b c = Upper a b := by omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hbudget : a*b*c ≤ (L a b+c)*Upper a b := by
    apply (_root_.ceilDiv_le_iff_le_mul hd).mp
    rw [← hden]
    exact hr.le
  have hp : c ≤ (Upper a b-c)*L a b := by
    rw [hs] at hbudget
    rw [Nat.sub_mul]
    have he : (Upper a b + L a b + 1)*c =
        c*Upper a b + c*L a b + c := by ring
    rw [he,Nat.add_mul,Nat.mul_comm (L a b) (Upper a b)] at hbudget
    omega
  obtain ⟨n,hn⟩ : ∃ n, a = n+3 := ⟨a-3,by omega⟩
  obtain ⟨m,hm⟩ : ∃ m, b = m+1 := ⟨b-1,by omega⟩
  subst a b
  unfold SpanAt
  rw [hr]
  have hl : L (n+3) (m+1) = n+2+m := by unfold L; omega
  rw [hl] at hp
  rcases lt_or_eq_of_le hb with hab | hab
  · apply nodal_span (n := n) (m := m) (d := Upper (n+3) (m+1)-c) (w := n+3)
      (by omega) le_rfl (by omega) rfl (Nat.add_sub_of_le hc.le)
    rwa [show n+3+m-1 = n+2+m by omega]
  · have hnm : n+2 = m := by omega
    have he : Upper (n+3) (m+1) = m*m := by
      change (n+2)*m = _
      rw [hnm]
    apply nodal_span (n := n) (m := m) (d := Upper (n+3) (m+1)-c) (w := m)
      le_rfl (by omega) (by omega) rfl (Nat.add_sub_of_le hc.le)
    rw [hnm] at hp
    exact square_budget ((Nat.add_sub_of_le hc.le).trans he) hp

theorem penultimate_grid (h : Strict a b c)
    (hE : deficit a b c ≤ L a b + 1) : GridSpan a b c (expected a b c) := by
  rcases lt_or_eq_of_le hE with hlt|heq
  · exact Boundary.strict_terminal_grid h (by omega)
  · exact grid_of_complex (penultimate_span h heq)

#print axioms penultimate_span
#print axioms penultimate_grid
end RectangularH3.Nodal
