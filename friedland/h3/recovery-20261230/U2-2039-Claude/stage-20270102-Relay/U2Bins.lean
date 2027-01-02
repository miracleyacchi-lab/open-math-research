import U2SeatsFull
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Finset
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000
set_option Elab.async false
open scoped Classical
variable {a n : ℕ} (u : Relay.Plan a) (i : Fin a) (t : Fin 3)

def bin := (univ : Finset u.Point).filter fun x => u.blk x=i ∧ u.tag x=t
def pool := (u.bin i t).filter u.padPoint

theorem mem_bin (x : u.Point) : x∈u.bin i t ↔ u.blk x=i ∧ u.tag x=t := by simp [bin]
theorem mem_pool (x : u.Point) : x∈u.pool i t ↔ u.blk x=i ∧ u.tag x=t ∧ u.padPoint x := by
  rw [pool,mem_filter,mem_bin,and_assoc]

def tooth (s : Bool) (j : Fin (u.h i)) : u.Point := ⟨i,.inl (j,s)⟩
theorem tooth_inj (s : Bool) : Function.Injective (u.tooth i s) := by
  intro p q e
  simpa [tooth] using e
def tone (s : Bool) : Fin 3 := if s then 1 else 0
theorem bin_count (s : Bool) :
    (u.bin i (tone s)).card=u.h i+(u.pool i (tone s)).card := by
  let V := univ.image (u.tooth i s)
  have eq : u.bin i (tone s)=V∪u.pool i (tone s) := by
    ext x
    rw [mem_union,mem_pool,mem_bin]
    rcases x with ⟨p,v⟩
    by_cases r : p=i
    · subst p
      rcases v with ⟨j,_|_⟩|j <;> cases s <;> simp [V,blk,tag,tone,padPoint,tooth]
    have no : (⟨p,v⟩ : u.Point)∉V := by
      intro h
      obtain ⟨j,_,e⟩ := mem_image.mp h
      exact r (congrArg u.blk e).symm
    simp [blk,r,no]
  have sep : Disjoint V (u.pool i (tone s)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have e := ((u.mem_pool _ _ _).mp hx').2.2
    simp [padPoint,tooth] at e
  rw [eq,card_union_of_disjoint sep]
  unfold V
  rw [card_image_of_injective _ (u.tooth_inj i s),card_univ,Fintype.card_fin]

theorem stars : u.bin i 2=u.pool i 2 := by
  ext x
  rw [mem_bin,mem_pool]
  exact ⟨fun h=>⟨h.1,h.2,u.marked_pad h.2⟩,fun h=>⟨h.1,h.2.1⟩⟩

theorem pool_count (w len : ℕ) (bound : w+len≤u.pad i)
    (criterion : ∀j,u.extra i j=t ↔ w≤j.val ∧ j.val<w+len) :
    (u.pool i t).card=len := by
  let f : Fin len → u.Point := fun j => ⟨i,.inr ⟨w+j.val,by omega⟩⟩
  have inj : Function.Injective f := by
    intro j k e
    simpa [f,Fin.ext_iff] using e
  have eq : u.pool i t=univ.image f := by
    ext x
    rw [mem_pool,mem_image]
    constructor
    · rcases x with ⟨p,v⟩
      rintro ⟨r,h,⟨j,eq⟩⟩
      change p=i at r
      subst p
      change Fin (u.pad i) at j
      change v=Sum.inr j at eq
      subst v
      obtain ⟨l,b⟩ := (criterion j).mp h
      refine ⟨⟨j.val-w,by omega⟩,mem_univ _,?_⟩
      simp [f,Nat.add_sub_of_le l]
    rintro ⟨j,_,rfl⟩
    exact ⟨rfl,(criterion ⟨w+j.val,by omega⟩).mpr (by simp),_,rfl⟩
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

#print axioms bin_count
#print axioms pool_count
end
end RectangularH3.U2Jan.Relay.Plan
