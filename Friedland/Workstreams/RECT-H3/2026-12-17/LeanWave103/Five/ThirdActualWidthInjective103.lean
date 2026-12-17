import EarlyPureSlotLists98
import ThirdActualWidthDistinct103

namespace RectangularH3.EarlyTransport46

noncomputable section
variable {J I G : Type} {d : I → J} {M : I → Nat} {Q : J → G → Nat}
  {w : J → Nat} {ok : I → G → Prop}

theorem pure_raw_middle_injective_actual103 {R : Type} (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) (g : G) {e : Nat} (he : 0 < e)
    (hs : ∀ j (p : (plan j).Packet), (plan j).dst p = g → (plan j).sz p ≤ e) (z : Fin e) :
    Function.Injective (fun u : {u : PureTickets98 (Q:=Q) (w:=w) g //
       cyclicClassSlot96 he u = z} => rawSlotMiddle98 plan raw g u.val) := by
  rintro ⟨⟨j,i,k⟩,hzi⟩ ⟨⟨l,i',k'⟩,hzj⟩ h
  let v := packetMiddleAddress98 (plan j) ⟨g,i⟩ k
  let v' := packetMiddleAddress98 (plan l) ⟨g,i'⟩ k'
  have hh : (⟨v.1,j,v.2⟩ : Σ g : G, Σ j : J, Fin (Q j g)) = ⟨v'.1,l,v'.2⟩ :=
    (classAllocation96 d M Q (fun j => (plan j).route)).injective (raw.injective h)
  have hl : j = l := congrArg (fun x : Σ g : G, Σ j : J, Fin (Q j g) => x.2.1) hh
  subst l
  have e1 := (Sigma.mk.inj_iff.mp hh).1
  have e2 :=
    congrArg (fun x : Σ g : G, Σ j : J, Fin (Q j g) => x.2.2.val) hh
  have lift (x y : Σ g, Fin (Q j g)) (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
    rcases x with ⟨x,i⟩
    rcases y with ⟨y,k⟩
    change x = y at h1
    subst y
    exact congrArg (Sigma.mk x) (Fin.ext h2)
  have hmid : v = v' := lift v v' e1 e2
  have hslot : receiverSlot he i = receiverSlot he i' := hzi.trans hzj.symm
  obtain ⟨hi,hk⟩ := occupied_middle_distinct_actual103 (plan j) g he (hs j) i i' k k' hslot hmid
  subst i'
  subst k'
  rfl


#print axioms pure_raw_middle_injective_actual103
end
end RectangularH3.EarlyTransport46

