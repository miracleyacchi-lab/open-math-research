import X2StarlessActualShortAvoid1140
import X2CollisionPlanes1140
import X2ShortPrimaryPhysicalNonzero1059
import X2ConcreteOutNext2033
import X2SamePairCotypeTop1444

namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
open scoped BigOperators

universe u
variable {k B Qi Ti C Qj Tj I J H : Type*} {U UC : Type u}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj] [IsEmpty Tj]
  [Fintype U] [Fintype UC] [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "Fi" => B ⊕ (Qi ⊕ Ti)
local notation "Fj" => C ⊕ (Qj ⊕ Tj)
local notation "Ej" => (Fj → k)

/-- Short physical H₀ with i.Out=g.Next in the same configuration.
Only the outgoing ambient extension is replaced. The exact original
primary bank, N, both donors' labels and all H₀ columns are preserved. -/
theorem x2_starless_short_collision_planes1140
    (t : Fin 3) (d r m dNext dOut : ℕ) (hr : r≤d) (hdpos : 0<d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card Fi) (hSmall : d-r≤m)
    (sl : Fi→k) (sᵢ₀ sᵢ₁ : k) (hs : Function.Injective sl)
    (h₀ : ∀ l : B,sl (.inl l)≠sᵢ₀) (ha : sᵢ₀≠sᵢ₁)
    (routine : Qi→J→k) (basicSecondary : C→J→k)
    (Ui Ug : Submodule k H) (P : H→ₗ[k](I→k))
    (hPU : P.ker=Ug) (hGap : finrank k Ui≤finrank k Ug+1)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank k Ui=finrank k (Fi→k))
    (hK : 1+d≤finrank k (I→k))
    (hShort : Fintype.card B+Fintype.card Ti+Fintype.card (Qj⊕Tj)≤Fintype.card J)
    (hW : d≤dNext) (hN : m≤dOut)
    (hNextDim : dNext=d+(finrank k H-finrank k Ui))
    (hOutDim : dOut=m+(finrank k H-finrank k Ui))
    (hPos : finrank k Ug<finrank k Ui→d-r<m) (hRankN : m≤finrank k (I→k))
    (hBud : m+(finrank k Ug+(![finrank k Ej,finrank k Ui,dNext] : Fin 3→ℕ) t-finrank k H)≤finrank k Ui)
    (sj dj : Fj→k) (sj₀ : k) (v : U→C→k) (vc : UC→C→k)
    (hv : LinearIndependent k v) (hsep : ∀ c : C,sj (.inl c)≠sj₀)
    (hRoom : Fintype.card U+1≤finrank k (I→k)) (hKj : finrank k (I→k)≤finrank k Ej) :
    let liftj : (C→k) → Ej := fun f => Sum.elim f (fun _ => 0)
    let Wj := span k (Set.range (liftj ∘ v))
    let Dj₀ := coordinateDiagonal (slopeDiagonal0113 sj sj₀)
    finrank k (Ej ⧸ Wj)=finrank k (H ⧸ Ui) →
    ∃ (a : (Fin (d-r)⊕Fin r)↪B) (b : (Fin (d-r)⊕Fin r)→B)
      (Del : Submodule k (J→k)) (z' : C⊕(Qj⊕Tj)→J→k)
      (Di : LiteralDonor0134 k B (Qi⊕Ti) I J) (Ψ : (Fi→k) ≃ₗ[k] Ui)
      (Next Out : Submodule k H) (N : Submodule k (Fi→k)) (Jj : Ej→ₗ[k] H),
      let w := massStripeW1352 (k:=k) a b
      let wp := fun t : Fin (d-r) => w (.inl t)
      let lift := nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti)
      let W := span k (Set.range (lift ∘ w))
      let WP := span k (Set.range (lift ∘ wp))
      let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₀))
      let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₁))
      let S := WP.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₁))
      let Jp := Ui.subtype.comp Ψ.toLinearMap
      let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,dj,(P.comp Jj)∘ownerCoordinate0453,z'⟩
      (∀ t,b t∉Set.range a) ∧ finrank k W=d ∧ finrank k N=m ∧
      S≤N ∧ Disjoint N W ∧ N⊓W₀=⊥ ∧ N⊓Wstar=S ∧
      (finrank k Ug<finrank k Ui→∃ x∈N,P (Jp x)≠0) ∧
      finrank k Next=dNext ∧ finrank k Out=dOut ∧
      Next ⊓ Ui=W.map Jp ∧ Out ⊓ Ui=N.map Jp ∧
      (Next.mkQ.comp Jp).ker=W ∧ (Out.mkQ.comp Jp).ker=N ∧
      Ui ⊔ Next=⊤ ∧ Out ⊔ Ui=⊤ ∧ Out ⊔ Ug=⊤ ∧
      Del=span k (Set.range (z'∘Sum.inr)) ∧
      LinearIndependent k (z'∘Sum.inr) ∧
      (∀ u : Qj⊕Tj,Del.mkQ (z' (.inr u))=0) ∧
      (∀ c : C,z' (.inl c)=basicSecondary c) ∧
      Di.y=(P.comp Jp)∘literalCoordinate0330 ∧ Di.slope=sl ∧ Di.speed=sl ∧
      (∀ q : Qi,Di.z (.inr (.inl q))=routine q) ∧
      Function.Injective Jj ∧ Function.Surjective (P.comp Jj) ∧
      Jj.range ⊔ Ui=⊤ ∧ Jj.range ⊔ Ug=⊤ ∧
      (Ui.mkQ.comp Jj).ker=Wj ∧ (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker ∧
      Disjoint (P.comp Jj).ker Wj ∧ Disjoint (P.comp Jj).ker (Wj.map Dj₀) ∧
      ((![Jj.range,Ui,Next] : Fin 3→Submodule k H) t⊔Ug=⊤) ∧
      Disjoint (Ug⊓Out) (Ug⊓(![Jj.range,Ui,Next] : Fin 3→Submodule k H) t) ∧
      finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w wp sj₀ v vc))) =
        Fintype.card (PrimaryMark0134 B Ti (Fin (d-r)⊕Fin r) (Fin (d-r)))+
          Fintype.card (SecondaryMark0134 Qj Tj U UC) := by
  intro liftj Wj Dj₀ hDim
  have hNext : finrank k Ui+(dNext-d)≤finrank k H := by
    have hu := Submodule.finrank_le Ui
    omega
  have hOut : finrank k Ui+(dOut-m)≤finrank k H := by
    have hu := Submodule.finrank_le Ui
    omega
  obtain ⟨a,b,Del,z',Di,Ψ,Next₀,Out₀,N,Jj,
    hb,hd,hm,hSN,hNW,hN0,hNs,hnz,hSepN,_,_,_,_,_,_,
    hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hJ,hY,hJNext,hJOut,hJW,hJW₀,hH₀⟩ :=
    x2_starless_actual_short_avoid1140 d r m dNext dOut hr hbudget hgt hCap hSmall sl sᵢ₀ sᵢ₁ hs h₀ ha
      routine basicSecondary Ui P hP hUi hK hShort hW hN hNext hOut
      (finrank k Ug<finrank k Ui) hPos hRankN sj dj sj₀ v vc hv hsep hRoom hKj hDim
  let Jp := Ui.subtype.comp Ψ.toLinearMap
  have hJpI : Function.Injective Jp := Subtype.val_injective.comp Ψ.injective
  have hJpR : Jp.range=Ui := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact (Ψ w).2
    · intro hx
      refine ⟨Ψ.symm ⟨x,hx⟩,?_⟩
      change ((Ψ (Ψ.symm ⟨x,hx⟩)):H)=x
      rw [Ψ.apply_symm_apply]
  let Y := P.comp Jp
  have hRank : finrank k Ui≤finrank k Ug+finrank k (N.map Y) := by
    by_cases hp : finrank k Ug<finrank k Ui
    · obtain ⟨x,hx,hxY⟩ := hnz hp
      have hNz : 0<finrank k (N.map Y) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨Y x,⟨x,hx,rfl⟩⟩,fun h=>hxY (congrArg Subtype.val h)⟩
      omega
    · omega
  have hJjUi : Jj.range ⊔ Ui=⊤ := by
    apply same_owner_cotype_top_of_exact_dim1444 Jj.range Ui Jj hJ rfl Wj hJNext
    rw [LinearMap.finrank_range_of_inj hJ]
    have h₁ := Wj.finrank_quotient_add_finrank
    have h₂ := Ui.finrank_quotient_add_finrank
    omega
  have hJjUg : Jj.range ⊔ Ug=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := hY (P x)
    change P (Jj y)=P x at hy
    refine Submodule.mem_sup.mpr ⟨Jj y,⟨y,rfl⟩,x-Jj y,?_,?_⟩
    · rw [← hPU]
      change P (x-Jj y)=0
      rw [map_sub,hy,sub_self]
    · rw [add_comm,sub_add_cancel]
  have hTopI : Ui⊔Ug=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u,hu⟩ := hP (P x)
    have he : P (u:H)=P x := hu
    refine Submodule.mem_sup.mpr ⟨(u:H),u.property,x-u,?_,?_⟩
    · rw [←hPU,LinearMap.mem_ker,map_sub,he,sub_self]
    · abel
  let w := massStripeW1352 (k:=k) a b
  let wp := fun l : Fin (d-r)=>w (.inl l)
  let W := span k (Set.range (nativeBasicLift0203 (K:=k) (E:=Qi⊕Ti) ∘ w))
  let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,dj,(P.comp Jj)∘ownerCoordinate0453,z'⟩
  have hAll : LinearIndependent k (literalCoreColumn0134 Di Dj w wp sj₀ v vc) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_sum]
    exact hH₀.symm
  have hLead := hAll.comp Sum.inl Sum.inl_injective
  let jj : Fin (d-r)⊕Fin r := if h : d-r>0 then .inl ⟨0,h⟩ else .inr ⟨0,by omega⟩
  have hBp : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hNZ := x2_short_primary_physical_nonzero1059 Di w wp Jp P hYi
    (hS.symm ▸ hs) (hD.trans hS.symm) hLead jj (Classical.choice hBp)
  have hWpos : 0<finrank k (W.map Y) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨Y (nativeBasicLift0203 (K:=k) (E:=Qi⊕Ti) (w jj)),⟨_,Submodule.subset_span ⟨jj,rfl⟩,rfl⟩⟩,
      fun h=>hNZ (congrArg Subtype.val h)⟩
  have hRankW : finrank k Ui≤finrank k Ug+finrank k (W.map Y) := by omega
  obtain ⟨Next,Out,hNext,hOut,hNextK,hOutK,hNU,hOU,hOG,hGO,hDis⟩ :=
    x2_collision_planes1140 t Ui Ug P Jp Jj W N hJpI hJpR hPU hNW.symm hSepN hTopI hJjUg
      (by rw [hJNext];exact hJW) hRankW hRank (by
        rw [hd,hm,←hNextDim,LinearMap.finrank_range_of_inj hJ]; exact hBud)
  have hND : finrank k Next=dNext := by rw [hNext,hd,←hNextDim]
  have hOD : finrank k Out=dOut := by rw [hOut,hm,←hOutDim]
  have hRead (O : Submodule k H) (K₀ : Submodule k (Fi→k)) (hK₀ : (O.mkQ.comp Jp).ker=K₀) :
      O⊓Ui=K₀.map Jp := by
    ext x
    constructor
    · rintro ⟨hxOut,hxUi⟩
      obtain ⟨y,hy⟩ := hJpR.symm ▸ hxUi
      refine ⟨y,?_,hy⟩
      rw [←hK₀]
      change (Submodule.Quotient.mk (Jp y) : H⧸O)=0
      rw [hy]
      exact (Submodule.Quotient.mk_eq_zero O).mpr hxOut
    · rintro ⟨y,hy,rfl⟩
      have hky : y∈(O.mkQ.comp Jp).ker := hK₀.symm ▸ hy
      refine ⟨(Submodule.Quotient.mk_eq_zero O).mp hky,?_⟩
      exact (Ψ y).2
  exact ⟨a,b,Del,z',Di,Ψ,Next,Out,N,Jj,
    hb,hd,hm,hSN,hNW,hN0,hNs,hnz,hND,hOD,hRead Next W hNextK,hRead Out N hOutK,hNextK,hOutK,
    (sup_comm _ _).trans hNU,hOU,hOG,
    hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hJ,hY,hJjUi,hJjUg,hJNext,hJOut,hJW,hJW₀,hGO,hDis,hH₀⟩

#print axioms x2_starless_short_collision_planes1140
end RectangularH3.X2
