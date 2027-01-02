import U2Marks
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Finset
noncomputable section
set_option maxHeartbeats 8600000
set_option maxRecDepth 34000
set_option Elab.async false
open scoped Classical
variable {a n : ℕ} (u : Relay.Plan a) (i j g : Fin a)

def dead := univ.filter (fun x => u.blk x=g ∨ next59 (u.blk x)=g)
def used := u.dead g ∪ u.bin i 0 ∪ u.bin i 2 ∪ u.bin j 1 ∪ u.bin j 2
def plain := univ \ u.used i j g
theorem dead_size : (u.dead g).card=u.M g+u.M (prev59 g) := by
  let q : ↥(u.dead g) ≃ ↥(zset193 u.blk next59 g) :=
    ⟨fun x => ⟨x.val,(mem_filter.mp x.property).2⟩,
     fun x => ⟨x.val,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩,fun _=>rfl,fun _=>rfl⟩
  have stay := (Nat.card_congr q).trans (u.dropped g)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using stay

theorem enough :
    Fintype.card u.Point-(u.M g+u.M (prev59 g))-((u.bin i 0).card+(u.bin i 2).card+
      (u.bin j 1).card+(u.bin j 2).card) ≤ Fintype.card ↥(u.plain i j g) := by
  let T := u.dead g
  let B := T∪u.bin i 0
  let C := B∪u.bin i 2
  let W := C∪u.bin j 1
  have t : T.card=u.M g+u.M (prev59 g) := u.dead_size g
  have b : B.card≤T.card+(u.bin i 0).card := card_union_le _ _
  have c : C.card≤B.card+(u.bin i 2).card := card_union_le _ _
  have w : W.card≤C.card+(u.bin j 1).card := card_union_le _ _
  have p : (u.used i j g).card≤W.card+(u.bin j 2).card := card_union_le _ _
  have card : (u.plain i j g).card+(u.used i j g).card=Fintype.card u.Point :=
    (card_sdiff_add_card_eq_card (subset_univ (u.used i j g))).trans card_univ
  rw [Fintype.card_coe]
  omega

def entry : ↥(u.plain i j g) ↪ u.Point := ⟨Subtype.val,Subtype.val_injective⟩
theorem stay (x : ↥(u.plain i j g)) : u.live g x.val := by
  have no := (mem_sdiff.mp x.property).2
  have off : x.val∉u.dead g := fun h =>
    no (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
  exact ⟨fun h => off (mem_filter.mpr ⟨mem_univ _,.inl h⟩),fun h =>
    off (mem_filter.mpr ⟨mem_univ _,.inr h⟩)⟩

theorem apart (x : ↥(u.plain i j g)) (y : u.Point)
    (hy : (u.blk y=i ∧ (u.tag y=0 ∨ u.tag y=2)) ∨ (u.blk y=j ∧ (u.tag y=1 ∨ u.tag y=2))) :
    x.val≠y := by
  rintro rfl
  apply (mem_sdiff.mp x.property).2
  simp only [used,mem_union,mem_bin]
  rcases hy with ⟨r,s|s⟩|⟨r,s|s⟩ <;> simp [r,s]

def binSlots (x : u.Point) :=
  if u.tag x=2 then u.pool (u.blk x) 0 else u.pool (u.blk x) (u.tag x)

theorem available (x : u.Point) (norm : u.tag x≠2) (y : u.Point) (hit : y∈u.binSlots x) :
    u.blk x=u.blk y ∧ u.tag x=u.tag y ∧ u.padPoint y := by
  rw [binSlots,if_neg norm,mem_pool] at hit
  exact ⟨hit.1.symm,hit.2.1.symm,hit.2.2⟩

#print axioms enough
#print axioms apart
end
end RectangularH3.U2Jan.Relay.Plan
