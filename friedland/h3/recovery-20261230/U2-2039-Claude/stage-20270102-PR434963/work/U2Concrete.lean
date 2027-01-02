import U2FreePatch
import U2CompactTest
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact.Plan
open Interpolate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 42000
variable {a b c r : ℕ} (u : Plan a)

/- An event may reuse a marked pair. Relations are indexed by the pair
   and its sign, not by the point at which it is used. -/
def links : Shape u.Link u.blk next59 A B u.tag u.pt u.p u.q u.toG where
  plus k := ⟨k.1.1,k.2,false⟩
  minus k := ⟨k.1.1,k.2,true⟩
  slots _ := ⟨rfl,rfl,rfl,rfl⟩
  dest k h := by
    rw [toG,if_neg (show u.tag k.1≠2 from h)]
    rfl

def schedule : Scheme u.links where
  target h := u.blk (u.tail h)
  mark h := signVec (u.L h.1 h.2.1) (u.R h.1 h.2.1) h.2.2
  plus k := ⟨rfl,rfl⟩
  minus := by
    rintro ⟨x,j⟩ ht g ne dg
    change u.tag x=2 at ht
    change g≠(if u.tag x=2 then u.pick x.1 j else send x.1 (u.tag x)) at ne
    change g=A x.1 ∨ g=B x.1 at dg
    rw [if_pos ht,pick,if_pos (show j.val<u.v x.1 by rw [u.allB];exact j.isLt)] at ne
    exact ⟨(dg.resolve_right ne).symm,rfl⟩

theorem noMark (h k : u.Link) : u.schedule.mark h (u.tail k)=0 :=
  signVan h.2.2 (u.apart ⟨h.1,h.2.1,false⟩ k) (u.apart ⟨h.1,h.2.1,true⟩ k)

theorem orth (h k : u.Link) :
    ∑ i, u.schedule.mark h i * (u.schedule.mark k i/2) = if h=k then 1 else 0 := by
  have dis (i j : Fin a) (x : Fin (u.h i)) (y : Fin (u.h j)) : u.L i x ≠ u.R j y := by
    intro e
    have h0 : (0:Fin 3)=1 := congrArg u.tag e
    contradiction
  rcases h with ⟨i,x,t⟩
  rcases k with ⟨j,y,s⟩
  simp only [schedule]
  by_cases eq : i=j
  · subst j
    by_cases eq' : x=y
    · subst y
      rw [signPair (dis i i x x)]
      simp
    have ll : u.L i x ≠ u.L i y := fun e => eq' (Fin.ext (congrArg u.num e))
    have rr : u.R i x ≠ u.R i y := fun e => eq' (Fin.ext (congrArg u.num e))
    rw [otherPair ll (dis i i x y) (dis i i y x).symm rr]
    simp [eq']
  have ll : u.L i x ≠ u.L j y := fun e => eq (congrArg u.blk e)
  have rr : u.R i x ≠ u.R j y := fun e => eq (congrArg u.blk e)
  rw [otherPair ll (dis i j x y) (dis j i y x).symm rr]
  simp [eq]

def slots : Slots u.schedule where
  dest := ⟨u.tail,u.tinj⟩
  src h := h.1
  dual h i := u.schedule.mark h i/2
  block _ := rfl
  empty h k := u.noMark h k
  zero h k := by change u.schedule.mark h (u.tail k)/2=0;rw [u.noMark,zero_div]
  support h i hi := by
    change signVec (u.L h.1 h.2.1) (u.R h.1 h.2.1) h.2.2 i/2=0
    rw [signVan _ (fun eq => hi (congrArg u.blk eq.symm)) (fun eq => hi (congrArg u.blk eq.symm)),zero_div]
  pair := u.orth

theorem cross (h : u.Link) : u.slots.src h ≠ u.schedule.target h := by
  rcases h with ⟨i,x,_|_⟩
  · exact (cycle59 (by have := u.lo;omega) i).2.2.2.1.symm
  exact (routes u.lo u.hi i).1.symm

theorem both_le (p : u.Point) : (both u.slots p).card ≤ u.h (u.blk p) := by
  let g := u.blk p
  let f : Fin (u.h g) → u.Link := fun x => ⟨g,x,false⟩
  have sub : both u.slots p ⊆ univ.image f := by
    rintro ⟨i,x,t⟩ ht
    obtain ⟨hd,hs⟩ := (mem_filter.mp ht).2
    have hz := (mem_filter.mp hd).2
    change i=g ∨ i=next59 g at hs
    rcases hs with e|e <;> subst i
    · cases t
      · exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
      obtain ⟨a0,a1,_⟩ := routes u.lo u.hi g
      exact (hz.elim a0 a1).elim
    cases t
    · obtain ⟨a0,a1,_⟩ := routes u.lo u.hi g
      exact (hz.elim a0 a1).elim
    obtain ⟨_,_,b0,b1,_⟩ := routes u.lo u.hi g
    exact (hz.elim b0 b1).elim
  exact (card_le_card sub).trans (card_image_le.trans (by simp [g]))

theorem zone_count (p : u.Point) :
    (zone u.blk next59 p).card = u.M (u.blk p) + u.M (next59 (u.blk p)) := by
  rw [← u.adj]
  simp [zone,Fintype.card_subtype]

theorem corrected (size : Fintype.card u.Point=r)
    (wide : ∀g,b+u.h g=u.M g+u.M (next59 g))
    (localRank : ∀g,FreePatch u.slots g b c) : GridSpan a b c r := by
  apply simultaneous_free u.slots (by have := u.lo;omega) size _ u.cross localRank
  intro p
  rw [u.zone_count,←wide]
  exact Nat.add_le_add_left (u.both_le p) _

#print axioms orth
#print axioms both_le
#print axioms corrected
end
end RectangularH3.U2Jan.Compact.Plan
