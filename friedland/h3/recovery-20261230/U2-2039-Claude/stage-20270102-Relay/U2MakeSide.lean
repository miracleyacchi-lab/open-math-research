import U2Bins
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Finset
noncomputable section
set_option maxHeartbeats 8200000
set_option maxRecDepth 29000
set_option Elab.async false
variable {a n : ℕ} (u : Relay.Plan a) (i : Fin a) (s : Bool)
theorem free_send (x : u.Point) (eq : u.blk x=i) (t : u.tag x=tone s)
    (j : Fin (u.h i)) :
    ∃ k,u.pt k=x ∧ u.toG k=send i (tone s) ∧
      ((u.p k=u.tooth i s j ∧ u.tag (u.q k)≠u.tag x) ∨
       (u.q k=u.tooth i s j ∧ u.tag (u.p k)≠u.tag x)) := by
  rcases x with ⟨p,v⟩
  change p=i at eq
  subst p
  refine ⟨⟨⟨i,v⟩,j⟩,rfl,?_,?_⟩
  · have ne : tone s≠2 := by cases s <;> decide
    simp [toG,t,ne]
  cases s
  · exact .inl ⟨rfl,by rw [t];exact (by decide : (1 : Fin 3)≠0)⟩
  exact .inr ⟨rfl,by rw [t];exact (by decide : (0 : Fin 3)≠1)⟩

include u in
theorem clear_send : i≠send i (tone s) ∧ next59 i≠send i (tone s) := by
  obtain ⟨_,e,f,l,m,_⟩ := u.distinct i
  cases s
  · exact ⟨Ne.symm e,Ne.symm f⟩
  exact ⟨Ne.symm l,Ne.symm m⟩

theorem side (card : (u.bin i (tone s)).card=n) :
    ∃ (e : Fin n ↪ u.Point) (d : Fin (u.h i) ↪ Fin n),
    Side209 u.blk next59 A B u.tag u.pt u.p u.q u.toG (send i (tone s)) e d ∧
    ∀j,u.blk (e j)=i ∧ u.tag (e j)=tone s := by
  let T := u.bin i (tone s)
  let E := Fintype.equivFinOfCardEq (show Fintype.card T=n by simpa [T] using card)
  let e : Fin n ↪ u.Point := ⟨fun j => (E.symm j).val,fun _ _ h => E.symm.injective (Subtype.ext h)⟩
  have info (j : Fin n) : u.blk (e j)=i ∧ u.tag (e j)=tone s :=
    (u.mem_bin _ _ _).mp (E.symm j).property
  have all (x : u.Point) (b : u.blk x=i) (t : u.tag x=tone s) : ∃j,e j=x :=
    ⟨E ⟨x,(u.mem_bin _ _ _).mpr ⟨b,t⟩⟩,congrArg Subtype.val (E.symm_apply_apply ⟨x,(u.mem_bin _ _ _).mpr ⟨b,t⟩⟩)⟩
  choose f ff using fun j => all (u.tooth i s j) rfl rfl
  let d : Fin (u.h i) ↪ Fin n := ⟨f,by
    intro j k h
    apply u.tooth_inj i s
    rw [←ff,←ff,h]⟩
  refine ⟨e,d,?_,info⟩
  refine ⟨⟨fun j k => (info j).1.trans (info k).1.symm,
    fun j k => (info j).2.trans (info k).2.symm⟩,?_,?_,?_,?_,?_⟩
  · exact fun j x b t => all x (b.symm.trans (info j).1) (t.symm.trans (info j).2)
  · intro j;rw [(info j).2];cases s <;>decide
  · intro j;rw [out181,(info j).1,(info j).2];rfl
  · intro j;rw [(info j).1];exact u.clear_send i s
  intro j k
  rw [show e (d j)=u.tooth i s j from ff j]
  exact u.free_send i s (e k) (info k).1 (info k).2 j

#print axioms side
end
end RectangularH3.U2Jan.Relay.Plan
