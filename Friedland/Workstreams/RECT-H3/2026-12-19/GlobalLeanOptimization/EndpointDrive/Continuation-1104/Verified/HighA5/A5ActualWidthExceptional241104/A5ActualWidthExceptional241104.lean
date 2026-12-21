import A5ActualWidthThinB1015

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

namespace A5B24
private def M : Fin 5 → ℕ := ![12,13,13,13,13]
private def d : Fin 5 → Fin 2 := ![0,1,1,1,0]
private def Q (j : Fin 2) : Fin 5 → ℕ :=
  if j=0 then ![0,0,12,13,0] else ![16,13,0,0,10]
private def w (j : Fin 2) : ℕ := j.val+1
private def sz (j : Fin 2) : Fin 12 → ℕ :=
  if j=0 then ![2,2,2,2,2,2,2,2,2,2,2,3] else ![3,3,3,4,3,3,3,4,3,3,3,4]
private def own (j : Fin 2) : Fin 12 → Fin 5 :=
  if j=0 then ![0,0,0,0,0,0,4,4,4,4,4,4] else ![1,1,1,1,2,2,2,2,3,3,3,3]
private def dst (j : Fin 2) : Fin 12 → Fin 5 :=
  if j=0 then ![2,2,2,2,2,2,3,3,3,3,3,3] else ![0,4,4,4,0,0,0,0,1,1,1,1]
private def srcStart (j : Fin 2) : Fin 12 → ℕ :=
  if j=0 then ![0,2,4,6,8,10,0,2,4,6,8,10] else ![0,3,6,9,0,3,6,9,0,3,6,9]
private def dstStart (j : Fin 2) : Fin 12 → ℕ :=
  if j=0 then ![0,2,4,6,8,10,0,2,4,6,8,10] else ![0,0,3,6,3,6,9,12,0,3,6,9]

private abbrev Slots (j : Fin 2) := Σ t : Fin 12, Fin (sz j t)
private abbrev Owners (j : Fin 2) := Σ i : {i : Fin 5 // d i = j}, Fin (M i.val)
private abbrev Receivers (j : Fin 2) := Σ g : Fin 5, Fin (Q j g)

private theorem src_class : ∀ j t, d (own j t) = j := by decide +kernel
private theorem src_room : ∀ j t, srcStart j t+sz j t≤M (own j t) := by decide +kernel
private theorem dst_room : ∀ j t, dstStart j t+sz j t≤Q j (dst j t) := by decide +kernel
private theorem packet_size : ∀ j t, w j+1≤sz j t ∧ sz j t≤2*(w j+1)-1 := by decide +kernel
private theorem packet_safe : ∀ j t, own j t≠dst j t ∧ finRotate 5 (own j t)≠dst j t := by decide +kernel
private theorem packet_fits : ∀ j t, sz j t≤30-(M (dst j t)+M ((finRotate 5).symm (dst j t))) := by
  decide +kernel

private def dstMap (j : Fin 2) (t : Slots j) : Receivers j :=
  ⟨dst j t.1, ⟨dstStart j t.1+t.2.val,
    (Nat.add_lt_add_left t.2.isLt _).trans_le (dst_room j t.1)⟩⟩
private def srcMap (j : Fin 2) (t : Slots j) : Owners j :=
  ⟨⟨own j t.1, src_class j t.1⟩, ⟨srcStart j t.1+t.2.val,
    (Nat.add_lt_add_left t.2.isLt _).trans_le (src_room j t.1)⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem dst_inj : ∀ (j : Fin 2) (x y : Slots j), dstMap j x=dstMap j y → x=y := by
  decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem src_inj : ∀ (j : Fin 2) (x y : Slots j), srcMap j x=srcMap j y → x=y := by
  decide +kernel
private theorem dst_card : ∀ j, Fintype.card (Slots j) = Fintype.card (Receivers j) := by decide +kernel
private theorem src_card : ∀ j, Fintype.card (Slots j) = Fintype.card (Owners j) := by decide +kernel

private noncomputable def dstEquiv (j : Fin 2) : Slots j ≃ Receivers j :=
  Equiv.ofBijective (dstMap j) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => dst_inj j _ _ h, dst_card j⟩)
private noncomputable def srcEquiv (j : Fin 2) : Slots j ≃ Owners j :=
  Equiv.ofBijective (srcMap j) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => src_inj j _ _ h, src_card j⟩)

private noncomputable def plan :
    PurePlans98 d M Q w (fun i g => i≠g ∧ finRotate 5 i≠g) :=
  fun j => {
    Packet := Fin 12
    sz := sz j
    dst := dst j
    src := fun t => ⟨own j t,src_class j t⟩
    start := dstStart j
    addr := dstEquiv j
    route := (dstEquiv j).symm.trans (srcEquiv j)
    sizes := fun t => Or.inr (packet_size j t)
    address := fun _ _ => ⟨rfl,rfl⟩
    origin := by
      intro t u
      change ((srcEquiv j) ((dstEquiv j).symm ((dstEquiv j) ⟨t,u⟩))).1 = _
      rw [Equiv.symm_apply_apply]
      rfl
    legal := by
      intro x
      obtain ⟨u,rfl⟩ := (dstEquiv j).surjective x
      change ((srcEquiv j) ((dstEquiv j).symm ((dstEquiv j) u))).1.val ≠ (dstEquiv j u).1 ∧
        finRotate 5 (((srcEquiv j) ((dstEquiv j).symm ((dstEquiv j) u))).1.val) ≠ (dstEquiv j u).1
      rw [Equiv.symm_apply_apply]
      exact packet_safe j u.1 }

theorem grid_5_24_30_split_one_1104 : GridSpan 5 24 30 (expected 5 24 30) := by
  classical
  have hr : (∑ g,M g)=expected 5 24 30 := by decide +kernel
  let roster : (Σ g,Fin (M g)) ≃ Fin (expected 5 24 30) :=
    (Fintype.equivFin _).trans (finCongr (by
      simpa only [Fintype.card_sigma,Fintype.card_fin] using hr))
  apply a5_width_canonical_origin_1015 (by decide : 3≤5) M roster d Q w plan
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro g j p h
    change dst j p = g at h
    subst g
    exact packet_fits j p
  · decide +kernel
  · decide +kernel

#print axioms grid_5_24_30_split_one_1104
end A5B24
end RectangularH3.Backwards107
