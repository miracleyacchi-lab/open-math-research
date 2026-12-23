import X2MarkedPhysicalRecord0450
import X2MarkedShortTops0411
namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
open scoped BigOperators
variable {k B Qi Ti C Qj Tj I J H : Type*}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj] [Subsingleton Tj]
  [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj]
  [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "Fi" => B ⊕ (Qi ⊕ Ti)
local notation "Fj" => C ⊕ (Qj ⊕ Tj)
local notation "Ej" => (Fj → k)

omit [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti] [Subsingleton Tj] [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj] [Fintype I] [Fintype J] [DecidableEq J] in
theorem x2_complete_marked_collision_i1140
    (d r dj rj m dNext dOut : ℕ) (hrj : rj≤dj)
    (Ui Ug : Submodule k H) (P : H→ₗ[k](I→k))
    (sl : Fi→k) (sj : Fj→k) (sI sJ : k) (starj : Tj)
    (hsj : Function.Injective sj)
    (hPU : P.ker=Ug) (hGap : finrank k Ui≤finrank k Ug+1)
    (hNextDim : dNext=d+(finrank k H-finrank k Ui))
    (hOutDim : dOut=m+(finrank k H-finrank k Ui))
    (hDimj : finrank k Ej-dj=finrank k (H⧸Ui))
    (Jp : (Fi→k)→ₗ[k]H) (Jj : Ej→ₗ[k]H)
    (Di : LiteralDonor0134 k B (Qi⊕Ti) I J) (z' : Fj→J→k)
    (w : (Fin (d-r)⊕Fin r)→B→k) (v : (Fin (dj-rj)⊕Fin rj)→C→k)
    (Next : Submodule k H) (N : Submodule k (Fi→k)) :
    let Wi := span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘ w))
    let WPi := span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘
      (fun l : Fin (d-r)=>w (.inl l))))
    let liftj := nativeBasicLift0203 (K:=k) (B:=C) (E:=Qj⊕Tj)
    let Wj := span k (Set.range (liftj ∘ v))
    let Wsj := span k (Set.range (ownerWave0453 (Q:=Qj) (S:=Tj) (fun l=>sj (.inl l))
      (sj (.inr (.inr starj))) ∘ v))
    let Sj := span k (Set.range ((ownerWave0453 (Q:=Qj) (S:=Tj) (fun l=>sj (.inl l))
      (sj (.inr (.inr starj))) ∘ v) ∘ (Sum.inl : Fin (dj-rj)→Fin (dj-rj)⊕Fin rj)))
    Function.Injective Jp → Jp.range=Ui → finrank k Next=dNext →
    finrank k Wi=d → finrank k N=m →
    WPi.map (coordinateDiagonal (slopeDiagonal0113 sl sI))≤N → Disjoint N Wi →
    (Next.mkQ.comp Jp).ker=Wi →
    (finrank k Ug<finrank k Ui→∃ x∈N,P (Jp x)≠0) →
    Disjoint N (P.comp Jp).ker →
    Di.y=(P.comp Jp)∘literalCoordinate0330 → Di.slope=sl → Di.speed=sl →
    LinearIndependent k v → Function.Injective Jj → Function.Surjective (P.comp Jj) →
    (Ui.mkQ.comp Jj).ker=Wj → (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker →
    Disjoint (P.comp Jj).ker Wj → (P.comp Jj).ker⊓Wsj=Sj →
    finrank k (liftj.range.map (P.comp Jj)) =
      min (finrank k (I→k)) (finrank k liftj.range-finrank k Sj) →
    (let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,sj,(P.comp Jj)∘ownerCoordinate0453,z'⟩;
      finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w (fun l : Fin (d-r)=>w (.inl l))
        sJ v (fun l : Fin rj=>v (.inr l))))) =
        Fintype.card (PrimaryMark0134 B Ti (Fin (d-r)⊕Fin r) (Fin (d-r)))+
        Fintype.card (SecondaryMark0134 Qj Tj (Fin (dj-rj)⊕Fin rj) (Fin rj))) →
    ∃ phys : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starj,
      Disjoint (Ug⊓phys.Out) (Ug⊓Ui) := by
  intro Wi WPi liftj Wj Wsj Sj hJpI hJpR hnd hd hm hSN hNW hnK hnz hSep hYi hSi hVi
    hv hJ hY hJNext hJOut hJW hJWs hB hH₀
  have hLift : Function.Injective liftj := fun x y h=>funext (fun b=>congrFun h (.inl b))
  have hWj : finrank k Wj=dj := by
    rw [finrank_span_eq_card (hv.map' liftj (LinearMap.ker_eq_bot.mpr hLift))]
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hrj]
  obtain ⟨hi,hji,hjg,Out,hOD,hOutK,hOutUi,hOutUg⟩ :=
    x2_marked_short_tops0411 Ui Ug Next P Jp Jj _ N Wj d m dNext dOut dj
      hPU hGap hJpI hJpR hnK hd hm hnd hNextDim hOutDim hnz hJ hY hJNext hWj hDimj
  have hSDim : finrank k Sj=dj-rj := by
    have hSepS (l : C) : sj (.inl l)≠sj (.inr (.inr starj)) :=
      fun h=>Sum.inl_ne_inr (hsj h)
    have hL := x2_starless_wave_independent2253 sj (sj (.inr (.inr starj)))
      (v ∘ (Sum.inl : Fin (dj-rj)→Fin (dj-rj)⊕Fin rj)) (hv.comp _ Sum.inl_injective) hSepS
    change finrank k (span k (Set.range (ownerWave0453 (Q:=Qj) (S:=Tj) (fun l=>sj (.inl l))
      (sj (.inr (.inr starj))) ∘ (v ∘ Sum.inl : Fin (dj-rj)→C→k))))=_
    rw [finrank_span_eq_card hL]
    exact Fintype.card_fin _
  have hLdim : finrank k liftj.range=Fintype.card C :=
    (LinearMap.finrank_range_of_inj hLift).trans (Module.finrank_fintype_fun_eq_card k)
  have hBexact : finrank k (liftj.range.map (P.comp Jj)) =
      min (finrank k (I→k)) (Fintype.card C-(dj-rj)) := by
    change finrank k (liftj.range.map (P.comp Jj)) =
      min (finrank k (I→k)) (finrank k liftj.range-finrank k Sj) at hB
    rwa [hLdim,hSDim] at hB
  have hJS : Sj≤(P.comp Jj).ker := le_trans (le_of_eq hJWs.symm) inf_le_left
  have hDis : Disjoint (Ug⊓Out) (Ug⊓Ui) := by
    apply Submodule.disjoint_def.mpr
    intro x hx ho
    have hU := ho.2
    rw [←hJpR] at hU
    obtain ⟨y,rfl⟩ := hU
    have hNy : y∈N := by
      rw [←hOutK]
      change (Submodule.Quotient.mk (Jp y) : H⧸Out)=0
      exact (Submodule.Quotient.mk_eq_zero Out).mpr hx.2
    have hP' : y∈(P.comp Jp).ker := by
      change P (Jp y)=0
      have hG := hx.1
      rw [←hPU] at hG
      exact hG
    rw [Submodule.disjoint_def.mp hSep y hNy hP',map_zero]
  exact ⟨{
    Jp:=Jp
    Jj:=Jj
    Di:=Di
    z':=z'
    w:=w
    v:=v
    Next:=Next
    Out:=Out
    N:=N
    hJpRange:=hJpR
    hNextDim:=hnd
    hOutDim:=hOD
    hUiNext:=hi
    hOutUi:=hOutUi
    hOutUg:=hOutUg
    hWi:=hd
    hN:=hm
    hSN:=hSN
    hNW:=hNW
    hNextKer:=hnK
    hOutKer:=hOutK
    hYi:=hYi
    hSi:=hSi
    hVi:=hVi
    hV:=hv
    hJjI:=hJ
    hYj:=hY
    hJjUi:=hji
    hJjUg:=hjg
    hJNext:=hJNext
    hJOut:=hJOut
    hJW:=hJW
    hJS:=hJS
    hBasic:=hBexact
    hH0:=hH₀ },hDis⟩

#print axioms x2_complete_marked_collision_i1140
end RectangularH3.X2
