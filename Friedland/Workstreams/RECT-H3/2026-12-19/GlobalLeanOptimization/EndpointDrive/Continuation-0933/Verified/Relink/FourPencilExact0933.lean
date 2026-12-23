import FourPencilBandOldHits0812

namespace RectangularH3.Backwards107
open ShortPencil.Wide

/-- No rotated Pencil gate, no fourth plane, and no smaller odd leftover
creates a second hidden coverage band in the actual four-axis interior. -/
theorem four_pencil_necessary_band0933 {b c d q : ℕ}
    (hs : Strict 4 b c) (hd : 0<d) (hdb : d+3≤b)
    (hr : expected 4 b c=2*b+d) (hc : c=b+2+d+q)
    (h : Certified 4 b c ∨ oddPencilActualHit2320 4 b c) :
    b≤2*d+6 ∧ d+3*q+6+c%2≤b := by
  have h4 := hs.ordered₁
  have hL : L 4 b=b+2 := by unfold L; omega
  have hLc : L 4 c=c+2 := by unfold L; omega
  have hLbc : L b c+2=b+c := by unfold L; omega
  rcases h with h|h
  · rcases h with h|h|h
    · obtain ⟨_,_,he,t,ht,ha,hm,hB⟩ := gate_iff.mp h
      have ht' : t=3 ∨ t=4 := by omega
      rcases ht' with rfl|rfl
      · rw [hr,hL] at hB
        rw [hr] at hm
        omega
      · rw [hr] at hm
        omega
    · obtain ⟨_,_,_,t,ht,ha,_,hB⟩ := gate_iff.mp h
      have hh := Nat.mul_le_mul_right (L 4 c) ha
      rw [hr,hLc] at hB
      rw [hLc] at hh
      omega
    · obtain ⟨_,_,_,t,ht,ha,_,hB⟩ := gate_iff.mp h
      have hh := Nat.mul_le_mul_right (L b c) ha
      have hB' : 2*(b*c)≤2*(2*b+d)+b*L b c := by
        rw [←hr]
        exact hB.trans (Nat.add_le_add_left hh _)
      have hprod := congrArg (fun z : ℕ => b*z) hc
      have hsum := congrArg (fun z : ℕ => b*z) hLbc
      have hbd := Nat.mul_le_mul_right d h4
      exfalso
      nlinarith [Nat.zero_le (b*q)]
  · rcases h with h|h|h
    · obtain ⟨_,ho,t,u,ht,htO,ha,hm,hB,huA,hu⟩ := h
      have ht3 : t=3 := by omega
      subst t
      have hu2 : 2≤u := by
        by_contra! hn
        have hu' : u=0 ∨ u=1 := by omega
        rcases hu' with rfl|rfl <;> rw [hr] at hu <;> simp at hu <;> omega
      rw [hr,hL] at hB
      rw [hr] at hm
      omega
    · obtain ⟨_,_,t,u,ht,htO,ha,hm,hB,huA,hu⟩ := h
      have hh := Nat.mul_le_mul_right (L 4 c) ha
      rw [hr,hLc] at hB
      rw [hLc] at hh
      omega
    · have hf : 4%2=1 := h.2.1
      omega

#print axioms four_pencil_necessary_band0933
end RectangularH3.Backwards107
