import U2Split212
open Finset Submodule Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 45000
variable {M Λ:Type} [Fintype M] [DecidableEq M] [Fintype Λ]

omit [DecidableEq M] in
theorem dot214 [DecidableEq Λ] (r:Λ→ℂ) (p:M↪Λ) (x:M→ℂ):
    (∑i,r i * ∑j,if p j=i then x j else 0)=∑j,r (p j)*x j:=by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  simp [mul_ite]

structure Two214 (rows:M→Λ→ℂ) (p:M↪Λ):Prop where
  pivot:∀i,rows i (p i)≠0
  stop:∀i j,i≠j→ rows i (p j)≠0→∀k,k≠i→ rows k (p i)=0

theorem Two214.free {rows:M→Λ→ℂ} {p:M↪Λ} (h:Two214 rows p):Free212 rows:=by
  classical
  intro j
  let v:M→ℂ:=fun i=>if i=j then (rows j (p j))⁻¹
      else -(rows i (p j)*(rows j (p j))⁻¹)/rows i (p i)
  refine ⟨fun t=>∑i,if p i=t then v i else 0,fun i=>?_⟩
  rw [dot214]
  have rest (k:M) (hne:k≠i) (hn:k≠j):rows i (p k)*v k=0:=by
    by_cases z:rows k (p j)=0
    · simp [v,hn,z]
    rw [h.stop k j hn z i (Ne.symm hne),zero_mul]
  by_cases ij:i=j
  · subst i
    rw [sum_eq_single j]
    · simp [v,h.pivot j]
    · exact fun k _ hk=>rest k hk hk
    simp
  have sub:({i,j}:Finset M)⊆univ:=subset_univ _
  rw [← sum_subset sub]
  · rw [sum_pair ij,if_neg ij]
    simp only [v,if_neg ij,if_pos rfl]
    rw [mul_div_cancel₀ _ (h.pivot i),neg_add_cancel]
  intro k _ hk
  simp only [mem_insert,mem_singleton,not_or] at hk
  exact rest k hk.1 hk.2

#print axioms Two214.free
end
end RectangularH3.U2Jan
