import WideTotalArm37
import WideCost33

/-! Independently selectable owner intervals. A discounted strip is
paid only once, after its owner count is chosen by global summation. -/
namespace RectangularH3.Wide29.Tickets
open Split26
variable {a q p w u T r l h w' T' l' h' R : ℕ}

theorem strip (ha : 3≤a) (hw : 0<w) (hu : u+2≤a) (hT : T+u=(a-1)*w)
    (hp : q≤p) (hr : r≤q) (hR : r≤T)
    (hc : u*(q-r)≤(p-q)*w) :
    NatRealized a q w r 0 (T-r) (p-r) := by
  obtain ⟨hm,hx⟩ := matrix_affordable hw hu hT
  have h₁ := Nat.le_mul_of_pos_left (w-1) (show 0<a-1 by omega)
  have h₂ : (p-q)*w+(q-r)*w=(p-r)*w := by
    rw [←Nat.add_mul,show p-q+(q-r)=p-r by omega]
  have h₃ : a*(q-r)*w≤(q-r)*T+w*(p-r) := by
    rw [Nat.mul_right_comm,←hx,Nat.add_mul,Nat.add_mul,
      Nat.mul_comm w (p-r),←h₂,Nat.mul_comm w (q-r),Nat.mul_comm T (q-r)]
    omega
  have G : NatRealized a (q-r) w 0 0 T (p-r) := by
    by_cases h₀ : q-r=0
    · rw [h₀];exact realized_bc (emptyC ..)
    exact Poles.total_arm ha (by omega) (by omega) (by omega) h₃
  have H : Piece a 1 w T 1 := Piece.matrix (by omega) hm
  have F := H.copies r (by rw [Nat.one_mul];omega)
  rw [Nat.one_mul] at F
  apply realized_bc
  have J := realized_nat_split a w r (q-r) r 0 0 0 0 (p-r) (T-r)
    (by rw [Nat.add_zero];exact realized_bc F)
    (by rw [Nat.sub_add_cancel hR];exact realized_bc G)
  rwa [Nat.zero_add (p-r),Nat.add_sub_of_le hr] at J

structure Band (a q p w T l h : ℕ) : Prop where
  ordered : l≤h
  cost : h≤T
  chart : ∀ r : ℕ, l≤r → r≤h → r≤p → NatRealized a q w r 0 (T-r) (p-r)

theorem single (ha : 3≤a) (hw : 0<w) (hu : u+2≤a) (hT : T+u=(a-1)*w)
    (hp : q≤p) (hl : l≤h) (hh : h≤q) (hR : h≤T)
    (hc : u*(q-l)≤(p-q)*w) :
    Band a q p w T l h := by
  refine ⟨hl,hR,?_⟩
  intro r h₀ h₁ _
  exact strip ha hw hu hT hp (by omega) (by omega)
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h₀ q)).trans hc)

theorem Band.add (F : Band a q p w T l h) (G : Band a q p w' T' l' h') :
    Band a q p (w+w') (T+T') (l+l') (h+h') := by
  have h₀ := F.ordered
  have h₁ := G.ordered
  have h₂ := F.cost
  have h₃ := G.cost
  refine ⟨by omega,by omega,?_⟩
  intro r hl hh hp
  let i := min h (r-l')
  let j := r-i
  have hi : l≤ i ∧ i≤h ∧ i≤p := by unfold i;omega
  have hj : l'≤j ∧ j≤h' ∧ j≤p := by unfold j i;omega
  have he : r=i+j := by unfold j i;omega
  rw [show T+T'-r=T-i+(T'-j) by omega,he]
  apply realized_nat_split a q w w' i j 0 0 (T-i) (T'-j) (p-(i+j))
  · rw [show p-(i+j)+j=p-i by omega]
    exact F.chart i hi.1 hi.2.1 hi.2.2
  · rw [show p-(i+j)+i=p-j by omega]
    exact G.chart j hj.1 hj.2.1 hj.2.2

theorem Band.zero (a q p : ℕ) : Band a q p 0 0 0 0 :=
  ⟨le_rfl,le_rfl,fun _ _ _ _ => emptyC ..⟩

theorem Band.times (F : Band a q p w T l h) (n : ℕ) :
    Band a q p (n*w) (n*T) (n*l) (n*h) := by
  induction n with
  | zero => simpa only [Nat.zero_mul] using zero a q p
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ih.add F

theorem Band.finish (F : Band a q p w T l h) (hl : l≤p) (hh : p≤h) (ht : T≤R) :
    NatRealized a q w p 0 (R-p) 0 := by
  have H := F.chart p hl hh le_rfl
  rw [Nat.sub_self] at H
  exact moreY H (by omega)

#print axioms strip
#print axioms single
#print axioms Band.add
#print axioms Band.times
#print axioms Band.finish
end RectangularH3.Wide29.Tickets
