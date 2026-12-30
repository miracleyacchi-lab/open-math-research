import FAFullPacket1335Labels
open scoped BigOperators
namespace FAHall2039.FAFullPacket1335
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem groupMass : ∀i:Owner,(∑ j:Fin (ng i),p i j)=M i := by decide +kernel
theorem groupParameters : ∀ (i:Owner)(j:Fin (ng i)),
    d i+1≤main i j ∧ tail i j≤d i ∧ main i j+tail i j=p i j ∧
    mask i j<2^(d i+tail i j) := by decide +kernel
theorem groupPosBound : ∀ (i:Owner)(j:Fin (ng i))(v:Fin (p i j)),
    gstart i j+v.val<M i := by decide +kernel
def groupPos (i:Owner)(x:Σ j:Fin (ng i),Fin (p i j)):Fin (M i) :=
  ⟨gstart i x.1+x.2.val,groupPosBound i x.1 x.2⟩
theorem groupPos_inj (i:Owner) : Function.Injective (groupPos i) := by
  have h:∀ (i:Owner)(x y:Σ j:Fin (ng i),Fin (p i j)),groupPos i x=groupPos i y→x=y := by decide +kernel
  exact fun _ _ hxy=>h i _ _ hxy
def groupEmbedding (i:Owner) : (Σ j:Fin (ng i),Fin (p i j))↪Fin (M i) :=
  ⟨groupPos i,groupPos_inj i⟩

theorem groupPos_surj : ∀ i:Owner,Function.Surjective (groupPos i) := by
  have h:∀(i:Owner)(v:Fin (M i)),∃ x:Σ j:Fin (ng i),Fin (p i j),groupPos i x=v := by decide +kernel
  exact h

/-- Original V24 (56) and actual per-position arm split. -/
def armsFromMask (i:Owner)(j:Fin (ng i))(v:Fin (p i j)):Nat :=
  if v.val<main i j then slot34 (d i) (d i) 0 (mask i j) v.val
  else slot34 (d i) (tail i j) (d i) (mask i j) (v.val-main i j)
theorem armsMaskExact : ∀ (i:Owner)(j:Fin (ng i))(v:Fin (p i j)),
    armsB i j v=armsFromMask i j v ∧ armsA i j v+armsB i j v=d i := by decide +kernel
theorem groupSentExact : ∀ (i:Owner)(j:Fin (ng i)),
    (∑ v:Fin (p i j),armsA i j v)=sentA i j ∧
    (∑ v:Fin (p i j),armsB i j v)=sentB i j := by decide +kernel

end FAHall2039.FAFullPacket1335
