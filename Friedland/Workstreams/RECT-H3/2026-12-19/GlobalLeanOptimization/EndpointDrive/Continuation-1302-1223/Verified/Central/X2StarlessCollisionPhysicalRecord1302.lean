import X2StarlessShortCollisionAmbient1140
namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct Matrix MvPolynomial RectangularH3.EarlyTransport46
open scoped BigOperators

variable {k B Qi Ti C Qj Tj I J U UC : Type}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj] [IsEmpty Tj]
  [Fintype U] [Fintype UC] [Fintype I] [Fintype J] [DecidableEq J]
local notation "Fi" => B ⊕ (Qi ⊕ Ti)
local notation "Fj" => C ⊕ (Qj ⊕ Tj)
local notation "Ej" => (Fj → k)


/-- The exact used physical fields of the already accepted same-raw
starless-j collision witness. All output fields use a single x. -/
structure StarlessCollisionPhysical1302
    {a b R : ℕ} (idx : Fin 6→Fin a)
    (d r m dNext dOut : ℕ)
    (Ui Ug : Submodule k (Fin b→k)) (P : (Fin b→k)→ₗ[k](I→k))
    (sl : Fi→k) (sI : k) (sj dj : Fj→k) (sj₀ : k)
    (v : U→C→k) (vc : UC→C→k) where
  Jp : (Fi→k)→ₗ[k](Fin b→k)
  Jj : Ej→ₗ[k](Fin b→k)
  Di : LiteralDonor0134 k B (Qi⊕Ti) I J
  z' : Fj→J→k
  w : (Fin (d-r)⊕Fin r)→B→k
  Next : Submodule k (Fin b→k)
  Out : Submodule k (Fin b→k)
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
      (fun l : Fin (d-r)=>w (.inl l))))).map (coordinateDiagonal (slopeDiagonal0113 sl sI))≤N
  hNW : Disjoint N (span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘ w)))
  hNextKer : (Next.mkQ.comp Jp).ker=span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘ w))
  hOutKer : (Out.mkQ.comp Jp).ker=N
  hYi : Di.y=(P.comp Jp)∘literalCoordinate0330
  hSi : Di.slope=sl
  hVi : Di.speed=sl
  hJjI : Function.Injective Jj
  hYj : Function.Surjective (P.comp Jj)
  hJjUi : Jj.range⊔Ui=⊤
  hJjUg : Jj.range⊔Ug=⊤
  hJNext : (Ui.mkQ.comp Jj).ker=span k (Set.range (nativeBasicLift0203 (K:=k) (B:=C) (E:=Qj⊕Tj) ∘ v))
  hJOut : (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker
  hJW : Disjoint (P.comp Jj).ker (span k (Set.range (nativeBasicLift0203 (K:=k) (B:=C) (E:=Qj⊕Tj) ∘ v)))
  hH0 : let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,dj,(P.comp Jj)∘ownerCoordinate0453,z'⟩
    finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w (fun l : Fin (d-r)=>w (.inl l))
      sj₀ v vc))) = Fintype.card (PrimaryMark0134 B Ti (Fin (d-r)⊕Fin r) (Fin (d-r)))+
      Fintype.card (SecondaryMark0134 Qj Tj U UC)
  x : (Σ u : Fin a, Fin b × Fin (balancedOwner100 a R u))→k
  GO : Submodule k (Fin b→k)
  hx : ∀ u : Fin 5, ((x2LiteralOwnerMatrix0225 (m:=balancedOwner100 a R) (b:=b)
      (idx u.castSucc)).map (eval x)).mulVecLin.range=(![Jj.range,Ui,Next,Ug,Out] : Fin 5→_) u
  hxGO : ((x2LiteralOwnerMatrix0225 (m:=balancedOwner100 a R) (b:=b) (idx 5)).map (eval x)).mulVecLin.range=GO
  hGOU : GO⊔Ug=⊤
  hGOD : finrank k GO=balancedOwner100 a R (idx 5)
  hGDis : Disjoint (Ug⊓Out) (Ug⊓GO)
theorem x2_starless_collision_physical_record1302
    {a b R : ℕ} (ha₀ : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6→Fin a) (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a))
    (t : Fin 3) (hCollision : idx 5=idx (Fin.castLE (by decide : 3≤6) t))
    (hNext : idx 4=finRotate a (idx 3))
    (hOut : idx 5=(G.trans (finRotate a)) (idx 3))
    (hD : ∀ u,2≤balancedOwner100 a R u+balancedOwner100 a R (finRotate a u)-b)
    (hDout : ∀ u,balancedOwner100 a R u+balancedOwner100 a R (finRotate a u)-b
      < b-balancedOwner100 a R ((G.trans (finRotate a)) u))
    (d r m dNext dOut : ℕ) (hr : r≤d) (hdpos : 0<d)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card Fi) (hSmall : d-r≤m)
    (sl : Fi→k) (sᵢ₀ sᵢ₁ : k) (hs : Function.Injective sl)
    (h₀ : ∀ l : B,sl (.inl l)≠sᵢ₀) (ha : sᵢ₀≠sᵢ₁)
    (routine : Qi→J→k) (basicSecondary : C→J→k)
    (Ui Ug : Submodule k (Fin b→k)) (P : (Fin b→k)→ₗ[k](I→k))
    (hPU : P.ker=Ug)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank k Ui=finrank k (Fi→k))
    (hK : 1+d≤finrank k (I→k))
    (hShort : Fintype.card B+Fintype.card Ti+Fintype.card (Qj⊕Tj)≤Fintype.card J)
    (hW : d≤dNext) (hN : m≤dOut)
    (hNextDim : dNext=d+(finrank k (Fin b→k)-finrank k Ui))
    (hOutDim : dOut=m+(finrank k (Fin b→k)-finrank k Ui))
    (hPos : finrank k Ug<finrank k Ui→d-r<m) (hRankN : m≤finrank k (I→k))
    (hBud : m+(finrank k Ug+(![finrank k Ej,finrank k Ui,dNext] : Fin 3→ℕ) t-finrank k (Fin b→k))≤finrank k Ui)
    (sj dj : Fj→k) (sj₀ : k) (v : U→C→k) (vc : UC→C→k)
    (hv : LinearIndependent k v) (hsep : ∀ c : C,sj (.inl c)≠sj₀)
    (hRoom : Fintype.card U+1≤finrank k (I→k)) (hKj : finrank k (I→k)≤finrank k Ej) :
    let M := balancedOwner100 a R
    Fintype.card Fj=M (idx 0) → finrank k Ui=M (idx 1) → dNext=M (idx 2) →
    finrank k Ug=M (idx 3) → dOut=M (idx 4) →
    Fintype.card U=M (idx 0)+M (idx 1)-b →
    Nonempty (StarlessCollisionPhysical1302 (J:=J) (R:=R) idx d r m dNext dOut Ui Ug P sl sᵢ₁ sj dj sj₀ v vc) := by
  classical
  intro M hCardj hDi hDn hDg hDo hUc
  obtain ⟨a₀,b₀,Del,z',Di,Ψ,Next,Out,N,Jj,hb,hWd,hNm,hSN,hNW,_,_,_,hND,hOD,_,_,
    hNextKer,hOutKer,hUiNext,hOutUi,hOutUg,_,_,_,_,hYi,hSi,hVi,_,hJ,hY,hJUi,hJUg,
    hJNext,hJOut,hJW,_,hH₀,x,GO,hx,hxGO,hGOU,hGOD,hGDis⟩ :=
    x2_starless_short_collision_ambient1140 ha₀ G idx hFirst t hCollision hNext hOut hD hDout
      d r m dNext dOut hr hdpos hbudget hgt hCap hSmall sl sᵢ₀ sᵢ₁ hs h₀ ha routine basicSecondary
      Ui Ug P hPU hP hUi hK hShort hW hN hNextDim hOutDim hPos hRankN hBud
      sj dj sj₀ v vc hv hsep hRoom hKj hCardj hDi hDn hDg hDo hUc
  let Jp := Ui.subtype.comp Ψ.toLinearMap
  have hJpRange : Jp.range=Ui := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact (Ψ v).2
    · intro hy
      refine ⟨Ψ.symm ⟨y,hy⟩,?_⟩
      exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨y,hy⟩)
  exact ⟨⟨Jp,Jj,Di,z',massStripeW1352 (k:=k) a₀ b₀,Next,Out,N,hJpRange,
    hND,hOD,hUiNext,hOutUi,hOutUg,hWd,hNm,hSN,hNW,hNextKer,hOutKer,hYi,hSi,hVi,
    hJ,hY,hJUi,hJUg,hJNext,hJOut,hJW,hH₀,x,GO,hx,hxGO,hGOU,hGOD,hGDis⟩⟩
#print axioms x2_starless_collision_physical_record1302
end RectangularH3.X2
