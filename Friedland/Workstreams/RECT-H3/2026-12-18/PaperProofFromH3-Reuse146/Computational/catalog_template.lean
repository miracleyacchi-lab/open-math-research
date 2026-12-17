import CenteredOverlap146

namespace RectangularH3.Centered.FloorRoster
open Packet
abbrev OverlayFormat146 := Nat × Nat × Nat × Nat

/-- Uniform sizes turn every receiver test into one scalar check. -/
theorem overlapUniformGrid146 {a b c m : ℕ} (ha : 4≤a)
    (hm : 0<m) (hb : m<b) (hw : b≤2*m)
    (he : 3*m≤c) (hd : 2*m-b<b-m)
    (cap : 4*m≤c ∨ (2*m-b)+2≤b-m)
    (demand : (c-2*m)*(b-m)-(a*m-2*m)≤m*(2*m-b)) :
    GridSpan a b c (a*m) := by
  have each : ∀ i : Fin a, size (a*m) i = m := uniform_size (by omega)
  apply allPrimaryOverlapGrid146 ha (Nat.mul_pos (by omega) hm)
    (fun i => by rw [each]; exact hb)
    (fun i j => by rw [each,each]; omega)
    (fun g => by rw [each,each]; omega)
  intro g
  simp only [each]
  have hcap : m+m≤c-(m+m) ∨ m+m-b+2≤b-m := by
    rcases cap with hc | hc
    · left; omega
    · right; omega
  refine ⟨by omega,by omega,by omega,hcap,?_⟩
  simpa only [← Nat.two_mul, Nat.sub_sub] using demand

def uniformAccept146 (q : OverlayFormat146) : Prop :=
  let (a,b,c,m) := q
  4≤a ∧ 0<m ∧ m<b ∧ b≤2*m ∧ 3*m≤c ∧ 2*m-b<b-m ∧
    (4*m≤c ∨ 2*m-b+2≤b-m) ∧
    (c-2*m)*(b-m)-(a*m-2*m)≤m*(2*m-b) ∧
    a*m=(a*b*c+(a+b+c-2)-1)/(a+b+c-2)
instance (q : OverlayFormat146) : Decidable (uniformAccept146 q) := by
  rcases q with ⟨a,b,c,m⟩
  unfold uniformAccept146
  infer_instance

def unevenAccept146 (a b c r : ℕ) : Prop :=
  if ha : 4 ≤ a then 0 < r ∧ r = (a*b*c+(a+b+c-2)-1)/(a+b+c-2) ∧
  (∀ i : Fin a, size r i < b ∧ b ≤ 2*size r i) ∧
  (∀ g : Fin a,
    let g0 := reverse g ⟨0, by omega⟩
    let i := reverse g ⟨1, by omega⟩
    let j := reverse g ⟨2, by omega⟩
    let e := c - (size r g + size r g0)
    let k := b - size r g
    let d := fun s => size r s + size r (succ s) - b
    size r g + size r g0 ≤ c ∧ size r i ≤ e ∧ size r j ≤ e ∧ d i < k ∧
      (size r i+size r j≤e ∨ d i+2≤k) ∧
      e*k - (r-size r g-size r g0) ≤ size r i*d i)
  else False
instance (a b c r : ℕ) : Decidable (unevenAccept146 a b c r) := by
  unfold unevenAccept146
  split <;> infer_instance

__GENERATED__

theorem overlayUniformCatalog146_grid {a b c m : ℕ} (h : (a,b,c,m) ∈ uniformChunks146.flatten) :
    GridSpan a b c ((a*b*c+(a+b+c-2)-1)/(a+b+c-2)) := by
  obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp h
  have allOK := List.all_eq_true.mp uniformChunks146_pass xs hxs
  have ok : uniformAccept146 (a,b,c,m) := of_decide_eq_true (List.all_eq_true.mp allOK _ hx)
  rcases ok with ⟨ha,hm,hb,hw,he,hd,hcap,hneed,hr⟩
  rw [←hr]
  exact overlapUniformGrid146 ha hm hb hw he hd hcap hneed

theorem overlayUnevenCatalog146_grid {a b c r : ℕ} (h : (a,b,c,r) ∈ unevenChunks146.flatten) :
    GridSpan a b c ((a*b*c+(a+b+c-2)-1)/(a+b+c-2)) := by
  obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp h
  have allOK := List.all_eq_true.mp unevenChunks146_pass xs hxs
  have ok : unevenAccept146 a b c r := of_decide_eq_true (List.all_eq_true.mp allOK _ hx)
  unfold unevenAccept146 at ok
  split at ok
  next ha =>
    rcases ok with ⟨hr, he, hb, hgroups⟩
    rw [←he]
    apply allPrimaryOverlapGrid146 ha hr (fun i => (hb i).1) _ (fun g => (hgroups g).1)
      (fun g => (hgroups g).2)
    intro i j
    have hi := (hb i).2
    have hj := (hb j).2
    omega
  next => contradiction

#print axioms overlayUniformCatalog146_grid
#print axioms overlayUnevenCatalog146_grid
end RectangularH3.Centered.FloorRoster
