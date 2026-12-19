import HallPilotData

open scoped BigOperators
namespace RectangularH3.Packet.HallPilot
set_option maxRecDepth 15000
set_option maxHeartbeats 22000000

theorem pt (g : Fin 25) (v : Fin (m g)) :
    ∃ S : Finset (Fin (m g)), S.card + n g v = K g ∧
      ∀ l ∈ S, Allowed L 25 55 g (.inl (arr g l),.inl (arr g v)) := by
  classical
  let i := owner (arr g v)
  obtain ⟨w,hw⟩ := lab_hit (arr g v)
  change lab i w=arr g v at hw
  have H : color (lab i w)=g := by rw [hw,arr_color]
  have hc (l : Fin (M i)) : l ∈ grp i g ↔ L.center (lab i l)=L.center (lab i w) := by
    simp [grp,L,H,Nat.cast_inj,Fin.val_inj]
  have hlen : d i<(grp i g).card := by
    have h := grp_len (arr g v)
    rwa [arr_color] at h
  have hnext : ∀ l, L.owner (lab (next i) l)=L.dest (lab i w) := by
    intro l
    simp [L,lab_owner]
  obtain ⟨f,hf⟩ := group_rows (b:=25) (c:=55) L g (lab i) (lab (next i)) (mp _) 
    ((lab_same _).sumElim (lab_same _) (lab_diff (next_ne i))) w
    (by intro l; simp [L,lab_owner])
    (by intro l; simp [L,lab_owner])
    hnext (body_eq i) (grp i g) hlen hc (by intro l hl; simpa [grp,L] using hl)
  have hex : ∀ k, ∃ j, arr g j=lab i (f k) := by
    intro k
    apply arr_hit
    simpa [grp] using (hf k).1
  choose map hm using hex
  have hinj : Function.Injective map := by
    intro x y hxy
    apply f.injective
    apply lab_same i
    rw [← hm x, ← hm y,hxy]
  let S : Finset (Fin (m g)) := Finset.univ.image map
  refine ⟨S,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
    exact slot_load g v
  · intro l hl
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
    rw [hm j,← hw]
    exact (hf j).2

theorem place (g : Fin 25) : Nonempty (Placement L 25 55 g) := by
  have hcol := arr_color g
  have hdiff {i : Fin 25} (h : i=g ∨ i=prev g) (x : Fin (M i)) (v : Fin (m g)) :
      lab i x≠arr g v := by
    intro he
    have hn := route_external (arr g v)
    have hoo : owner (arr g v)=i := (congrArg owner he).symm.trans (lab_owner i x)
    rw [hoo,hcol v] at hn
    rcases h with rfl|rfl
    · exact hn.1 rfl
    · exact hn.2 (prev_next g)
  apply reserve_variable L g (lab g) (lab (prev g)) (arr g)
    ((lab_same g).sumElim ((lab_same _).sumElim (arr_inj g) (hdiff (Or.inr rfl))) ?_)
    (lab_owner g) ?_ (n g) (pt g) (by decide) (widths g).1 (widths g).2.1 (widths g).2.2 (room g)
  · intro i x
    cases x with
    | inl x => exact lab_diff (prev_ne g) i x
    | inr x => exact hdiff (Or.inl rfl) i x
  · intro v l
    have h := Allowed.full (L:=L) (b:=25) (c:=55) (lab (prev g) v) (lab (prev g) l)
      (by simp [L,lab_owner]) (by simp [L,lab_owner])
    simpa [L,lab_owner,prev_next] using h

/-- The original Hall-pilot format, now by an unconditional pure-group
physical proof with all recipient slots accounted for. -/
theorem grid_25_25_55 : GridSpan 25 25 55 (expected 25 25 55) := by
  have he : expected 25 25 55 = 334 := by decide
  rw [he]
  exact grid_of_placements L fun g => Classical.choice (place g)

#print axioms grid_25_25_55
end RectangularH3.Packet.HallPilot
