import EarlyPurePhysicalSupport98

/-! The occupied part of every receiving slot consists of the actual
distinct middle labels from the given physical multi-class routes. -/
namespace RectangularH3.EarlyTransport46

noncomputable section
variable {J I G : Type} {d : I → J} {M : I → Nat} {Q : J → G → Nat}
  {w : J → Nat} {ok : I → G → Prop}

abbrev PurePlans98 (d : I → J) (M : I → Nat) (Q : J → G → Nat)
    (w : J → Nat) (ok : I → G → Prop) :=
  ∀ j, PhysicalPacketPlan96 (fun i : {i : I // d i = j} => M i.val) (Q j)
    (w j+1) (fun i g => ok i.val g)

abbrev PureTickets98 (g : G) := cyclicClassUnits96 (fun j => Q j g) (fun j => w j+1)

def rawSlotEvaluation98 {R : Type} (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) (g : G) (u : PureTickets98 (Q:=Q) (w:=w) g) : R :=
  raw ((classAllocation96 d M Q (fun j => (plan j).route)) ⟨g,u.1,u.2.1⟩)

def rawSlotMiddle98 {R : Type} (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) (g : G) (u : PureTickets98 (Q:=Q) (w:=w) g) : R :=
  let v := packetMiddleAddress98 (plan u.1) ⟨g,u.2.1⟩ u.2.2
  raw ((classAllocation96 d M Q (fun j => (plan j).route)) ⟨v.1,u.1,v.2⟩)

theorem pure_raw_middle_mem_eval98 {R : Type} (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) (g : G) (u : PureTickets98 (Q:=Q) (w:=w) g) :
    rawSlotMiddle98 plan raw g u ∈ Set.range (rawSlotEvaluation98 plan raw g) := by
  let v := packetMiddleAddress98 (plan u.1) ⟨g,u.2.1⟩ u.2.2
  have hvg : v.1 = g := packet_middle_receiver98 _ _ _
  let i : Fin (Q u.1 g) := (congrArg (Q u.1) hvg) ▸ v.2
  refine ⟨⟨u.1,i,0⟩,?_⟩
  unfold rawSlotMiddle98 rawSlotEvaluation98
  apply congrArg (fun y => raw (classAllocation96 d M Q (fun j => (plan j).route) y))
  change (⟨g,u.1,i⟩ : Σ g : G, Σ j : J, Fin (Q j g)) = ⟨v.1,u.1,v.2⟩
  have hpair (v : Σ g' : G, Fin (Q u.1 g')) (hv : v.1 = g) :
      (⟨g,u.1,(congrArg (Q u.1) hv) ▸ v.2⟩ : Σ g : G, Σ j : J, Fin (Q j g)) =
        ⟨v.1,u.1,v.2⟩ := by
    rcases v with ⟨g',j⟩
    change g' = g at hv
    subst g'
    rfl
  exact hpair v hvg

theorem pure_raw_eval_consistent98 {R : Type} (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) {g : G} {e : Nat} (he : 0 < e)
    (u v : PureTickets98 (Q:=Q) (w:=w) g)
    (h : rawSlotEvaluation98 plan raw g u = rawSlotEvaluation98 plan raw g v) :
    cyclicClassSlot96 he u = cyclicClassSlot96 he v := by
  have hh := (classAllocation96 d M Q (fun j => (plan j).route)).injective (raw.injective h)
  have h' := congrArg (fun x : Σ g : G, Σ j : J, Fin (Q j g) => x.2.2.val) hh
  exact Fin.ext (congrArg (· % e) h')

theorem pure_raw_middle_injective98 {R : Type} (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) (g : G) {e : Nat} (he : 0 < e)
    (hs : ∀ j, 2*w j+1 ≤ e) (z : Fin e) :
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
  obtain ⟨hi,hk⟩ := occupied_middle_distinct98 (plan j) g he (hs j) i i' k k' hslot hmid
  subst i'
  subst k'
  rfl

theorem pure_physical_exterior98 {R : Type} (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) (owner : R → I)
    (howner : ∀ u, owner (raw u) = u.1)
    (g : G) (u : PureTickets98 (Q:=Q) (w:=w) g) :
    ok (owner (rawSlotEvaluation98 plan raw g u)) g ∧
      ok (owner (rawSlotMiddle98 plan raw g u)) g := by
  have he (v : PureTickets98 (Q:=Q) (w:=w) g) : ok (owner (rawSlotEvaluation98 plan raw g v)) g := by
    rw [rawSlotEvaluation98,howner]
    exact (plan v.1).legal ⟨g,v.2.1⟩
  obtain ⟨v,hv⟩ := pure_raw_middle_mem_eval98 plan raw g u
  exact ⟨he u,hv ▸ he v⟩

/-- When a physically unused filler becomes both middle and evaluation
at its assigned slot, repeated evaluation labels stay in exactly one
slot. This is the consistency premise of the common raw chart. -/
theorem pure_eval_with_fill_consistent98 {R C : Type} (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) (g : G) {e : Nat} (he : 0 < e)
    (fill : C ↪ R) (zFill : C → Fin e)
    (fresh : ∀ t, fill t ∉ Set.range (rawSlotEvaluation98 plan raw g)) :
    ∀ u v : PureTickets98 (Q:=Q) (w:=w) g ⊕ C,
      Sum.elim (rawSlotEvaluation98 plan raw g) fill u =
        Sum.elim (rawSlotEvaluation98 plan raw g) fill v →
      Sum.elim (cyclicClassSlot96 he) zFill u = Sum.elim (cyclicClassSlot96 he) zFill v := by
  rintro (u|u) (v|v) h
  · exact pure_raw_eval_consistent98 plan raw he u v h
  · exact (fresh v ⟨u,h⟩).elim
  · exact (fresh u ⟨v,h.symm⟩).elim
  · exact congrArg zFill (fill.injective h)

#print axioms pure_eval_with_fill_consistent98
#print axioms pure_physical_exterior98
#print axioms pure_raw_middle_injective98
#print axioms pure_raw_eval_consistent98
end
end RectangularH3.EarlyTransport46
