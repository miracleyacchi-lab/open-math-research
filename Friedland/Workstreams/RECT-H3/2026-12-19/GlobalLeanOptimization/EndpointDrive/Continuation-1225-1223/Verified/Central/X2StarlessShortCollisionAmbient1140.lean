import X2StarlessShortCollisionPlanes1140
import X2AmbientCollisionRead1059
import Mathlib.Tactic.FinCases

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

/-- The literal (77) + short H₀ witness in the single original six-owner
ambient coefficient table. No owner chart is changed by transport. -/
theorem x2_starless_short_collision_ambient1140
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
    let liftj : (C→k) → Ej := fun f => Sum.elim f (fun _ => 0)
    let Wj := span k (Set.range (liftj ∘ v))
    let Dj₀ := coordinateDiagonal (slopeDiagonal0113 sj sj₀)
    ∃ (a₀ : (Fin (d-r)⊕Fin r)↪B) (b₀ : (Fin (d-r)⊕Fin r)→B)
      (Del : Submodule k (J→k)) (z' : C⊕(Qj⊕Tj)→J→k)
      (Di : LiteralDonor0134 k B (Qi⊕Ti) I J) (Ψ : (Fi→k) ≃ₗ[k] Ui)
      (Next Out : Submodule k (Fin b→k)) (N : Submodule k (Fi→k)) (Jj : Ej→ₗ[k] (Fin b→k)),
      let w := massStripeW1352 (k:=k) a₀ b₀
      let wp := fun t : Fin (d-r) => w (.inl t)
      let lift := nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti)
      let W := span k (Set.range (lift ∘ w))
      let WP := span k (Set.range (lift ∘ wp))
      let W₀ := W.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₀))
      let Wstar := W.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₁))
      let S := WP.map (coordinateDiagonal (slopeDiagonal0113 sl sᵢ₁))
      let Jp := Ui.subtype.comp Ψ.toLinearMap
      let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,dj,(P.comp Jj)∘ownerCoordinate0453,z'⟩
      let X : Fin 5→Submodule k (Fin b→k) := ![Jj.range,Ui,Next,Ug,Out]
      (∀ t,b₀ t∉Set.range a₀) ∧ finrank k W=d ∧ finrank k N=m ∧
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
      (finrank k (span k (Set.range (literalCoreColumn0134 Di Dj w wp sj₀ v vc))) =
        Fintype.card (PrimaryMark0134 B Ti (Fin (d-r)⊕Fin r) (Fin (d-r)))+
          Fintype.card (SecondaryMark0134 Qj Tj U UC)) ∧
      ∃ (x : (Σ u : Fin a, Fin b × Fin (M u))→k) (GO : Submodule k (Fin b→k)),
        (∀ u : Fin 5,((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx u.castSucc)).map (eval x)).mulVecLin.range=X u) ∧
        ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx 5)).map (eval x)).mulVecLin.range=GO ∧
        GO⊔Ug=⊤ ∧ finrank k GO=M (idx 5) ∧ Disjoint (Ug⊓Out) (Ug⊓GO) := by
  classical
  intro M hCardj hDi hDn hDg hDo hUc liftj Wj Dj₀
  have hGap : finrank k Ui≤finrank k Ug+1 := by
    rw [hDi,hDg]
    have hi := (balanced_owner_bounds100 ha₀ (R:=R) (idx 1)).2
    have hg := (balanced_owner_bounds100 ha₀ (R:=R) (idx 3)).1
    change balancedOwner100 a R (idx 1)≤balancedOwner100 a R (idx 3)+1
    omega
  have hLift : Function.Injective
      (nativeBasicLift0203 (K:=k) (B:=C) (E:=Qj⊕Tj)) := by
    intro f g hf
    funext c
    exact congrFun hf (.inl c)
  have hv' : LinearIndependent k (liftj ∘ v) :=
    hv.map' (nativeBasicLift0203 (K:=k) (B:=C) (E:=Qj⊕Tj)) (LinearMap.ker_eq_bot.mpr hLift)
  have hWjdim : finrank k Wj=Fintype.card U := finrank_span_eq_card hv'
  have hDim : finrank k (Ej ⧸ Wj)=finrank k ((Fin b→k) ⧸ Ui) := by
    have h₁ := Wj.finrank_quotient_add_finrank
    have h₂ := Ui.finrank_quotient_add_finrank
    rw [hWjdim,Module.finrank_fintype_fun_eq_card,hCardj,hUc] at h₁
    rw [hDi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h₂
    obtain ⟨_,hPair,_⟩ := x2_paper_floor_cotype2159 ha₀ G hD hDout
    have hPairji : b≤M (idx 0)+M (idx 1) := hPair (idx 0) (idx 1)
    omega
  obtain ⟨a₀,b₀,Del,z',Di,Ψ,Next,Out,N,Jj,
    hb,hd,hm,hSN,hNW,hN0,hNs,hnz,hnd,hod,hnI,hoI,hnK,hoK,hnT,hoT,hSpan,
    hDel,hz,hkill,hzb,hYi,hS,hD',hRi,hJ,hY,hJNextTop,hJOutTop,hJNext,hJOut,hJW,hJW₀,hGO,hDis,hH₀⟩ :=
    x2_starless_short_collision_planes1140 t d r m dNext dOut hr hdpos hbudget hgt hCap hSmall
      sl sᵢ₀ sᵢ₁ hs h₀ ha routine basicSecondary Ui Ug P hPU hGap hP hUi hK hShort hW hN
      hNextDim hOutDim hPos hRankN hBud sj dj sj₀ v vc hv hsep hRoom hKj hDim
  let X : Fin 5→Submodule k (Fin b→k) := ![Jj.range,Ui,Next,Ug,Out]
  have hDj : finrank k Jj.range=M (idx 0) := by
    rw [LinearMap.finrank_range_of_inj hJ,Module.finrank_fintype_fun_eq_card]
    exact hCardj
  have hX (u : Fin 5) : finrank k (X u)=M (idx u.castSucc) := by
    fin_cases u
    · exact hDj
    · exact hDi
    · exact hnd.trans hDn
    · exact hDg
    · exact hod.trans hDo
  let id5 : Fin 5↪Fin a := ⟨idx ∘ Fin.castSucc,hFirst⟩
  let t5 : Fin 5 := t.castLE (by decide : 3≤5)
  have hc : idx 5=id5 t5 := hCollision
  have hXd : finrank k (X t5)=M (idx 5) := by
    rw [hc]; exact hX t5
  have hGO' : X t5⊔X 3=⊤ := by
    fin_cases t <;> first | exact hGO
  have hDis' : Disjoint (X 3⊓X 4) (X 3⊓X t5) := by
    fin_cases t <;> first | exact hDis
  obtain ⟨x,hx,_,_,_,_⟩ :=
    x2_ambient_collision_read1059 ha₀ G id5 t5 hNext (hc.symm.trans hOut)
      X hSpan hGO' hDis' hD hDout hX
  have hxGO : ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx 5)).map (eval x)).mulVecLin.range=X t5 := by
    rw [hc]; exact hx t5
  exact ⟨a₀,b₀,Del,z',Di,Ψ,Next,Out,N,Jj,hb,hd,hm,hSN,hNW,hN0,hNs,hnz,hnd,hod,
    hnI,hoI,hnK,hoK,hnT,hoT,hSpan,hDel,hz,hkill,hzb,hYi,hS,hD',hRi,hJ,hY,
    hJNextTop,hJOutTop,hJNext,hJOut,hJW,hJW₀,hH₀,x,X t5,hx,hxGO,hGO',hXd,hDis'⟩

#print axioms x2_starless_short_collision_ambient1140
end RectangularH3.X2
