import FAFullPacket1335FillData
open scoped BigOperators
namespace FAHall2039.FAFullPacket1335
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

/-- Exact injection of the real seat and local filler number via radix16,
using the actual K<16. No quadratic finite pair scan. -/
theorem fillerCode_inj (g:Owner) : Function.Injective (fillerCode g) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ he
  change s.val*16+u.val=t.val*16+v.val at he
  have k:=Ksmall g
  have hu:u.val<16 := by have:=u.isLt;omega
  have hv:v.val<16 := by have:=v.isLt;omega
  have e:s=t := Fin.ext (by omega)
  subst t
  have e:u=v := Fin.ext (by omega)
  cases e
  rfl

theorem fill_inj (g:Owner) : Function.Injective (fillLabel g) := by
  intro x y h
  apply fillerCode_inj g
  rw [←(fillerSiteAll g x).1,←(fillerSiteAll g y).1,h]
def fillEmbedding (g:Owner) : FillerSite g↪Label := ⟨fillLabel g,fill_inj g⟩
theorem fillAwayCurrent : ∀(g:Owner)(x:FillerSite g)(v:Fin (M g)),
    fillLabel g x≠ownerLabel ⟨g,v⟩ := by
  intro g x v h
  apply (fillerSiteAll g x).2.1
  rw [h,ownerCode_label]
theorem fillAwayPrev : ∀(g:Owner)(x:FillerSite g)(v:Fin (M (prev g))),
    fillLabel g x≠ownerLabel ⟨prev g,v⟩ := by
  intro g x v h
  apply (fillerSiteAll g x).2.2.1
  rw [h,ownerCode_label]
theorem fillDisjointReserve : ∀(g:Owner)(x:FillerSite g)(y:ReservedSite g),
    fillLabel g x≠reserveLabel g y := by
  intro g x y h
  have h0:reserveFlag g (fillLabel g x)=0 := (fillerSiteAll g x).2.2.2
  rw [h,reserveFlag_true] at h0
  contradiction

#print axioms ownerLabel_inj
#print axioms ownerLabel_surj
#print axioms groupEmbedding
#print axioms armsMaskExact
#print axioms reservedOwnerAway
#print axioms reserveEmbedding
#print axioms seatEmbedding
#print axioms actualLoad_eq
#print axioms actualSent
#print axioms fillEmbedding
#print axioms fillAwayCurrent
#print axioms fillAwayPrev
#print axioms fillDisjointReserve
end FAHall2039.FAFullPacket1335
