import X2MarkedPhysicalRecord0450
import X2FixedOutgoingReceiverCollisionNext1059
namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
variable {k B Qi Ti C Qj Tj I J H : Type*}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj]
  [Fintype I] [Fintype J] [DecidableEq J] [AddCommGroup H] [Module k H]
  [FiniteDimensional k H]
local notation "Fi" => B⊕(Qi⊕Ti)
local notation "Fj" => C⊕(Qj⊕Tj)

omit [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti] [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj] [Fintype I] [Fintype J] [DecidableEq J] in
/-- When the actual receiver's second outgoing owner is j, retain the
already constructed marked short H0 and both original frames. Only the
outgoing extension plane changes, with its prescribed primary kernel
and ranks unchanged. The triple intersection vanishes because the
secondary next-intersection is already disjoint from its projection ker. -/
theorem x2_marked_collision_j_record1059
    (d r dj rj m dNext dOut : ℕ)
    (Ui Ug : Submodule k H) (P : H→ₗ[k](I→k))
    (sl : Fi→k) (sj : Fj→k) (sI sJ : k) (starJ : Tj)
    (phys : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starJ)
    (hPU : P.ker=Ug)
    (hUi : finrank k Ui=finrank k (Fi→k))
    (hBudget : m+(finrank k Ug+Fintype.card Fj-finrank k H)≤finrank k Ui) :
    ∃ pnew : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starJ,
      pnew.Jp=phys.Jp ∧ pnew.Jj=phys.Jj ∧ pnew.Next=phys.Next ∧
      pnew.N=phys.N ∧ pnew.Di=phys.Di ∧ pnew.z'=phys.z' ∧
      pnew.w=phys.w ∧ pnew.v=phys.v ∧
      Disjoint (Ug⊓pnew.Out) (Ug⊓pnew.Jj.range) := by
  classical
  let Jp := phys.Jp
  let Jj := phys.Jj
  let S := phys.N.map Jp
  have hJR : Jp.range=Ui := phys.hJpRange
  have hR := Jp.finrank_range_add_finrank_ker
  rw [hJR,hUi] at hR
  have hJI : Function.Injective Jp :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hS : S≤Ui := by
    rintro x ⟨y,_,rfl⟩
    rw [←hJR]
    exact LinearMap.mem_range_self Jp y
  have hSD : finrank k S=m := by
    rw [show finrank k S=finrank k phys.N from
      (Submodule.equivMapOfInjective Jp hJI phys.N).finrank_eq.symm,phys.hN]
  have hSOut : phys.Out⊓Ui=S := by
    ext x
    constructor
    · rintro ⟨hxO,hxU⟩
      rw [←hJR] at hxU
      obtain ⟨y,rfl⟩ := hxU
      refine ⟨y,?_,rfl⟩
      rw [←phys.hOutKer]
      change Submodule.Quotient.mk (Jp y)=0
      exact (Submodule.Quotient.mk_eq_zero phys.Out).mpr hxO
    · rintro ⟨y,hy,rfl⟩
      have h := hy
      rw [←phys.hOutKer] at h
      change Submodule.Quotient.mk (Jp y)=0 at h
      exact ⟨(Submodule.Quotient.mk_eq_zero phys.Out).mp h,hS ⟨y,hy,rfl⟩⟩
  have hDis : Disjoint S (Ug⊓Jj.range) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    obtain ⟨v,rfl⟩ := hy.2
    have h0 : v∈(P.comp Jj).ker := by
      change P (Jj v)=0
      rw [←hPU] at hy
      exact hy.1
    have h1 : v ∈ (Ui.mkQ.comp Jj).ker := by
      change Submodule.Quotient.mk (Jj v)=0
      exact (Submodule.Quotient.mk_eq_zero Ui).mpr (hS hx)
    rw [phys.hJNext] at h1
    have hv := Submodule.disjoint_def.mp phys.hJW v h0 h1
    rw [hv,map_zero]
  have hJdim : finrank k Jj.range=Fintype.card Fj := by
    rw [LinearMap.finrank_range_of_inj phys.hJjI,Module.finrank_fintype_fun_eq_card]
  have hJtop := phys.hJjUg
  have hT := Submodule.finrank_sup_add_finrank_inf_eq Jj.range Ug
  rw [hJtop,finrank_top,hJdim,inf_comm] at hT
  have hBud : finrank k S + finrank k (Ug⊓Jj.range : Submodule k H) ≤ finrank k Ui := by
    rw [hSD]
    omega
  have hPrev := Submodule.finrank_sup_add_finrank_inf_eq phys.Out Ui
  rw [phys.hOutUi,finrank_top,hSOut,hSD,phys.hOutDim] at hPrev
  have hUiDim := Submodule.finrank_le Ui
  have hSle : S≤phys.Out := by rw [←hSOut]; exact inf_le_left
  have hA : phys.Out⊔(Ug⊔S)=⊤ := top_unique (by
    rw [←phys.hOutUg]; exact sup_le le_sup_left (le_sup_left.trans le_sup_right))
  have hB := Submodule.finrank_sup_add_finrank_inf_eq phys.Out (Ug⊔S)
  rw [hA,finrank_top,phys.hOutDim] at hB
  have hInf := Submodule.finrank_mono (le_inf hSle le_sup_right : S≤phys.Out⊓(Ug⊔S))
  rw [hSD] at hInf
  obtain ⟨Out,_,hO,hOU,hTopU,hTopG,hSep⟩ :=
    x2_fixed_outgoing_receiver_collision_next1059 Ui Ug Jj.range S hS hDis hBud (by omega)
  have hOD : finrank k Out=dOut := by rw [hO,hSD]; omega
  have hK : (Out.mkQ.comp Jp).ker=phys.N := by
    ext x
    change (Submodule.Quotient.mk (Jp x) : H⧸Out)=0 ↔ x∈phys.N
    rw [Submodule.Quotient.mk_eq_zero]
    have hxU : Jp x∈Ui := hJR ▸ LinearMap.mem_range_self Jp x
    constructor
    · intro hx
      have hi : Jp x∈Out⊓Ui := ⟨hx,hxU⟩
      rw [hOU] at hi
      obtain ⟨y,hy,hxy⟩ := hi
      exact hJI hxy ▸ hy
    · intro hx
      have hi : Jp x∈S := ⟨x,hx,rfl⟩
      rw [←hOU] at hi
      exact hi.1
  let pn : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starJ :=
    { phys with
      Out := Out
      hOutDim := hOD
      hOutUi := hTopU
      hOutUg := hTopG
      hOutKer := hK }
  exact ⟨pn,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hSep⟩
#print axioms x2_marked_collision_j_record1059
end RectangularH3.X2
