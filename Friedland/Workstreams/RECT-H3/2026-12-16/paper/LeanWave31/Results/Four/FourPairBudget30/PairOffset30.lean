import PairBudget30

/-! Two-monomial specialization of the compact paired layout. No
infinitesimal pole or blockwise asymptotic scale is needed. -/
namespace RectangularH3.Four.Bins.PairData
variable {k l m D δ : ℕ} (H : PairData k l m D δ)

def spent (m l j : ℕ) : ℕ := if m/l=1 then 2*j else start m l j
def initial (m l D δ : ℕ) : ℕ := m-δ-D-spent m l D
def first (m l D δ j : ℕ) : ℕ := initial m l D δ + spent m l j + j
def lead (m l D δ j : ℕ) : ℕ := first m l D δ (j+1)-1
def offset (m l j : ℕ) : ℕ := if spent m l (j+1) = spent m l j + m/l then 1 else 0

include H

theorem first_big : 2*(m/l)+2 ≤ initial m l D δ := by
  have hm := H.hm
  have hh := H.slack_strict
  have hδ := H.hd'
  have he := H.endpoint
  have h1 := H.qpos
  have h2 := H.step D
  have h3 := H.step (D+1)
  rw [show D+1+1=D+2 by rfl] at h3
  unfold initial spent
  split <;> omega

theorem first_end : first m l D δ D = m-δ := by
  have h_aux0 := H.first_big
  have hq := H.qpos
  unfold first initial at *
  omega

theorem step_size (j : ℕ) :
    m/l ≤ spent m l (j+1)-spent m l j ∧ 2 ≤ spent m l (j+1)-spent m l j ∧
    spent m l (j+1)-spent m l j ≤ m/l+1 := by
  have h_aux1 := H.qpos
  have h_aux2 := H.step j
  unfold spent
  split <;> omega

theorem first_incr (j : ℕ) :
    2 + first m l D δ j ≤ lead m l D δ j ∧
    m/l + first m l D δ j + offset m l j + 1 =
      lead m l D δ j + 2 * offset m l j := by
  have h_aux3 := H.step_size j
  unfold lead first offset
  split <;> omega

theorem offset_size (j : ℕ) (hj : j<D+2) :
    offset m l j ≤ 1 ∧ width k l m j + offset m l j ≤ m/l+2 := by
  have h_aux4 := H.width_eq j hj
  have h_aux5 := H.sizes j hj
  unfold offset spent
  split <;> split <;> omega

theorem first_mono : Monotone (first m l D δ) := by
  apply monotone_nat_of_le_succ
  intro n
  have h_aux6 := H.step_size n
  unfold first
  omega

theorem lead_bound (j : Fin D) : lead m l D δ j.val < m-δ := by
  have h_aux7 := H.first_mono (show j.val+1≤D from j.isLt)
  have h_aux8 := H.first_end
  have h_aux9 := H.hl'
  have h_aux10 := H.hd'
  have h_aux11 := H.hl
  unfold lead
  omega

theorem gap_marker {i j : Fin D} (h : i<j) :
    lead m l D δ i.val + 1 ≤ first m l D δ j.val := by
  have h_aux12 := H.first_mono (show i.val+1≤j.val from h)
  have h_aux13 := H.first_incr i.val
  unfold lead at *
  omega

theorem lead_big (j : Fin D) : m/l+2 ≤ lead m l D δ j.val := by
  have h_aux14 := H.first_big
  have hq := H.qpos
  have h_aux15 := H.first_incr j.val
  unfold first at *
  omega

theorem direct_guard (j : Fin D) (i : ℕ) (hi : i<D+2) :
    width k l m i+(m/l+2) ≤ lead m l D δ j.val := by
  have h_aux16 := H.first_big
  have h_aux17 := H.sizes i hi
  have h_aux18 := H.first_incr j.val
  unfold first at h_aux18
  omega

omit H in
theorem paired_example : Strict 4 10 20 ∧ Shape.Opposite.Asym.Paired 10 20 := by
  refine ⟨⟨by decide,by decide,by decide,by decide⟩,2,7,7,1,?_⟩
  decide

#print axioms first_big
#print axioms first_end
#print axioms offset_size
#print axioms lead_bound
#print axioms direct_guard
#print axioms paired_example
end RectangularH3.Four.Bins.PairData
