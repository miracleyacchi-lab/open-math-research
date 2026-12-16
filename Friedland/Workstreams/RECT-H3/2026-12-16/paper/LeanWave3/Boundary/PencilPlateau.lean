import DirectPacking
import PencilJoin
import BoundaryPlateau

/-! A divisibility band for all excesses. The core may be transposed
before attaching the pencil blocks; only a square core is excluded. -/
namespace RectangularH3.Packing
open Nodal

variable {a b c u q num r : ℕ}

theorem nodal_core {T : Type} [Fintype T] (ha : 4 ≤ a) (hu : 3 ≤ u)
    (hne : a ≠ u) (s : T ↪ Fin ((a-1)*(u-1))) (hc : Fintype.card T ≤ a+u-1) :
    ∃ x : Fin ((a-1)*(u-1)) → Fin a → ℂ,
      ∃ y : Fin ((a-1)*(u-1)) → Fin u → ℂ, Direct s x y := by
  rcases lt_or_gt_of_ne hne with hh|hh
  · obtain ⟨n,hn⟩ : ∃ n, a=n+3 := ⟨a-3,by omega⟩
    obtain ⟨m,hm⟩ : ∃ m, u=m+1 := ⟨u-1,by omega⟩
    subst a u
    exact direct_list (w := n+3) (by omega) le_rfl (by omega) (by simp) s
      (by omega)
  · obtain ⟨n,hn⟩ : ∃ n, u=n+3 := ⟨u-3,by omega⟩
    obtain ⟨m,hm⟩ : ∃ m, a=m+1 := ⟨a-1,by omega⟩
    subst a u
    obtain ⟨x,y,hxy⟩ := direct_list (w := n+3) (n := n) (m := m)
      (by omega) le_rfl (by omega) (by simp [Nat.mul_comm]) s (by omega)
    exact ⟨y,x,direct_swap hxy⟩

theorem direct_pencils {T : Type} [Fintype T] (ha : 4 ≤ a) (hu : 3 ≤ u)
    (hne : a ≠ u) (hsize : a+u-1 = q+2) (hb : b = u+num*(q+1))
    (hr : r = (a-1)*(u-1)+num*((q+1)*(a-2)+q))
    (hs : Fintype.card T ≤ q+2) (s : T ↪ Fin r) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, Direct s x y := by
  classical
  obtain ⟨n,hn⟩ : ∃ n, a=n+3 := ⟨a-3,by omega⟩
  subst a
  let R := Fin ((n+2)*(u-1))
  have hcap : Fintype.card T ≤ Fintype.card R := by
    simp only [R,Fintype.card_fin]
    refine hs.trans ?_
    rw [← hsize]
    have hh : (n+2)*(u-1) = (n+1)*(u-2) + n+u := by
      have hn : n+2=n+1+1 := by omega
      have hu' : u-1=(u-2)+1 := by omega
      conv_lhs => rw [hn,hu',Nat.add_mul,Nat.mul_add,one_mul,mul_one]
      omega
    rw [hh]
    have hmin := Nat.mul_le_mul_left (n+1) (show 1 ≤ u-2 by omega)
    simp only [Nat.mul_one] at hmin
    omega
  obtain ⟨t⟩ : Nonempty (T ↪ R) := Function.Embedding.nonempty_of_card_le hcap
  obtain ⟨x,y,hd⟩ := joint_witness (num := num) (q := q) t hs
    (nodal_core ha hu hne t (by omega))
  let J := JointLabels n q num R
  let f : Fin r ≃ J := Fintype.equivOfCardEq (by
    simp only [J,JointLabels,Aux,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_option,R]
    exact hr)
  let e : Fin b ≃ JointCols q num (Fin u) := Fintype.equivOfCardEq (by
    simpa only [JointCols,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod] using hb)
  exact direct_transport (s := ⟨fun p => Sum.inl (t p), fun _ _ h => t.injective (Sum.inl.inj h)⟩)
    (direct_relabel (Equiv.refl _) e hd) f s le_rfl

theorem pencils_span (ha : 4 ≤ a) (hu : 3 ≤ u) (hne : a ≠ u)
    (hsize : a+u-1 = q+2) (hb : b = u+num*(q+1))
    (hr : r = (a-1)*(u-1)+num*((q+1)*(a-2)+q))
    (hc : c ≤ r) (hcost : c ≤ (r-c)*(q+1)) :
    ComplexSpan a b c r := by
  apply span_of_direct (d := r-c) (w := q+1) (Nat.add_sub_of_le hc) hcost
  intro T i hc s
  exact direct_pencils ha hu hne hsize hb hr hc s

theorem strict_pencils_grid (h : Strict a b c) (hu : 3 ≤ u) (hne : a ≠ u)
    (hsize : a+u-1 = q+2) (hb : b = u+num*(q+1))
    (hE : deficit a b c = (num+1)*(q+2)) :
    GridSpan a b c (expected a b c) := by
  let r := expected a b c
  have hden : a+b+c-2 = L a b+c := by unfold L; have := h.first; omega
  have hL : L a b = (num+1)*(q+1) := by
    unfold L
    rw [hb,Nat.add_mul,one_mul]
    omega
  have hsplit :
      a*b = ((a-1)*(u-1)+num*((q+1)*(a-2)+q)) + (num+1)*(q+2) := by
    have hus : u=(u-1)+1 := by omega
    have has : a=(a-2)+2 := by have := h.first; omega
    have hae : a-1=(a-2)+1 := by have := h.first; omega
    have hcore : a*u = (a-1)*(u-1)+(q+2) := by
      have hq : q+2 = (a-2)+(u-1)+2 := by have := h.first; omega
      rw [hae,hq]
      conv_lhs => rw [has,hus]
      ring
    have hpencil : a*(q+1) = (q+1)*(a-2)+q+(q+2) := by
      conv_lhs => rw [has]
      ring
    rw [hb,Nat.mul_add,Nat.mul_left_comm a num,hcore,hpencil]
    ring
  have hr : r = (a-1)*(u-1)+num*((q+1)*(a-2)+q) := by
    unfold deficit at hE
    change a*b-r = _ at hE
    have : 0 < (num+1)*(q+2) := Nat.mul_pos (by omega) (by omega)
    omega
  have hp : a*b*c ≤ (L a b+c)*r := by
    apply (_root_.ceilDiv_le_iff_le_mul (show 0 < L a b+c by
      have := h.first
      unfold L
      omega)).mp
    rw [← hden]
    exact le_rfl
  have hnc : 0 < num+1 := by omega
  have hbudget : (num+1)*(c*(q+2)) ≤ (num+1)*(r*(q+1)) := by
    have ha : a*b = r + (num+1)*(q+2) := by omega
    have hh : (r + (num+1)*(q+2))*c ≤ ((num+1)*(q+1)+c)*r := by simpa only [ha,hL] using hp
    have hps : ((num+1)*(q+2))*c ≤ ((num+1)*(q+1))*r := by
      rw [Nat.add_mul r ((num+1)*(q+2)) c, Nat.add_mul ((num+1)*(q+1)) c r,
        Nat.mul_comm c r] at hh
      omega
    simpa only [Nat.mul_assoc,mul_comm (q+2) c,mul_comm (q+1) r] using hps
  have hp' : c*(q+2) ≤ r*(q+1) := Nat.le_of_mul_le_mul_left hbudget hnc
  have hc : c ≤ r := by
    rw [show q+2=q+1+1 by omega,Nat.mul_add,Nat.mul_one] at hp'
    by_contra! hh
    have hj := Nat.mul_le_mul_right (q+1) hh.le
    omega
  apply grid_of_complex
  apply pencils_span h.first hu hne hsize hb hr hc
  rw [show q+2=q+1+1 by omega,Nat.mul_add,Nat.mul_one] at hp'
  rw [Nat.sub_mul]
  omega

/-- The even second normal layer away from the one square core and the
two narrowest even differences. The remaining Gate statuses are explicit. -/
theorem normal_two_even_grid (h : Strict a b c)
    (hE : deficit a b c = L a b+2) (he : Even (a+b))
    (hwide : a+4 ≤ b) (hne : b ≠ 3*a-2) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨m,hm⟩ := he
  let t := m-a
  have ht : b=a+2*t := by dsimp [t]; omega
  have hu : 3 ≤ t+1 := by omega
  have hoa : t+1 ≠ a := by omega
  apply strict_pencils_grid (u := t+1) (num := 1) (q := a+t-2) h hu (Ne.symm hoa)
  · have := h.first; omega
  · have := h.first; omega
  · unfold L at hE
    have := h.first
    omega

#print axioms normal_two_even_grid
#print axioms direct_pencils
#print axioms strict_pencils_grid
end RectangularH3.Packing
