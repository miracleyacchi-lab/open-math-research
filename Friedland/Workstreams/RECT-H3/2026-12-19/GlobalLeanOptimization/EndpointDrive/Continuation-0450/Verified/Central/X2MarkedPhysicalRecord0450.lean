import X2MarkedActualShort0338
namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
open scoped BigOperators

variable {k B Qi Ti C Qj Tj I J H : Type*}
  [Field k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj]
  [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module k H]
local notation "Fi" => B⊕(Qi⊕Ti)
local notation "Fj" => C⊕(Qj⊕Tj)

/-- Only the actual physical fields consumed by the native slot readback.
No independent abstract admission or dominance assumption is hidden here.
All vectors, owner intersections and (78) are tied to Jp,Jj and the fixed P. -/
structure MarkedShortPhysical0450
    (d r dj rj m dNext dOut : ℕ)
    (Ui Ug : Submodule k H) (P : H→ₗ[k](I→k))
    (sl : Fi→k) (sj : Fj→k) (sI sJ : k) (starJ : Tj) where
  Jp : (Fi→k)→ₗ[k]H
  Jj : (Fj→k)→ₗ[k]H
  Di : LiteralDonor0134 k B (Qi⊕Ti) I J
  z' : Fj→J→k
  w : (Fin (d-r)⊕Fin r)→B→k
  v : (Fin (dj-rj)⊕Fin rj)→C→k
  Next : Submodule k H
  Out : Submodule k H
  N : Submodule k (Fi→k)
  hJpRange : Jp.range=Ui
  hNextDim : finrank k Next=dNext
  hOutDim : finrank k Out=dOut
  hUiNext : Ui⊔Next=⊤
  hOutUi : Out⊔Ui=⊤
  hOutUg : Out⊔Ug=⊤
  hWi : finrank k (span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘ w)))=d
  hN : finrank k N=m
  hSN : (span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘
        (fun l : Fin (d-r)=>w (.inl l))))).map
          (coordinateDiagonal (slopeDiagonal0113 sl sI))≤N
  hNW : Disjoint N (span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘ w)))
  hNextKer : (Next.mkQ.comp Jp).ker=span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘ w))
  hOutKer : (Out.mkQ.comp Jp).ker=N
  hYi : Di.y=(P.comp Jp)∘literalCoordinate0330
  hSi : Di.slope=sl
  hVi : Di.speed=sl
  hV : LinearIndependent k v
  hJjI : Function.Injective Jj
  hYj : Function.Surjective (P.comp Jj)
  hJjUi : Jj.range⊔Ui=⊤
  hJjUg : Jj.range⊔Ug=⊤
  hJNext : (Ui.mkQ.comp Jj).ker=span k (Set.range (nativeBasicLift0203 (K:=k) (B:=C) (E:=Qj⊕Tj) ∘ v))
  hJOut : (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker
  hJW : Disjoint (P.comp Jj).ker (span k (Set.range (nativeBasicLift0203 (K:=k) (B:=C) (E:=Qj⊕Tj) ∘ v)))
  hJS : span k (Set.range ((ownerWave0453 (Q:=Qj) (S:=Tj) (fun l=>sj (.inl l))
      (sj (.inr (.inr starJ))) ∘ v) ∘ (Sum.inl : Fin (dj-rj)→Fin (dj-rj)⊕Fin rj)))≤(P.comp Jj).ker
  hBasic : finrank k ((nativeBasicLift0203 (K:=k) (B:=C) (E:=Qj⊕Tj)).range.map (P.comp Jj)) =
    min (finrank k (I→k)) (Fintype.card C-(dj-rj))
  hH0 : let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,sj,(P.comp Jj)∘ownerCoordinate0453,z'⟩
    finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w (fun l : Fin (d-r)=>w (.inl l))
      sJ v (fun l : Fin rj=>v (.inr l))))) =
      Fintype.card (PrimaryMark0134 B Ti (Fin (d-r)⊕Fin r) (Fin (d-r)))+
      Fintype.card (SecondaryMark0134 Qj Tj (Fin (dj-rj)⊕Fin rj) (Fin rj))

end RectangularH3.X2
