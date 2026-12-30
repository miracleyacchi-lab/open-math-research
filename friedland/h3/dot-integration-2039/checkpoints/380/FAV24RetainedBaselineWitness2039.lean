import FAV24RetainedSparkSelectionV22039
import FAV24RetainedBaselineBoxes2039
import SignedSeat2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

/-- Two disjoint true marked subsets can be prescribed simultaneously on
one actual coordinate matrix; no independent projection is selected. -/
theorem extendTwoMarked2039 {A B O V : Type*} [Inhabited V]
    (pin : A↪O) (fill : B↪O) (apart : ∀j i,fill j≠pin i)
    (base : A→V) (extra : B→V) :
    ∃F:O→V,(∀i,F (pin i)=base i) ∧ ∀j,F (fill j)=extra j := by
  classical
  let F₀ := Function.extend pin base (fun _=>default)
  let F := Function.extend fill extra F₀
  refine ⟨F,?_,?_⟩
  · intro i
    have outside : pin i∉Set.range fill := by
      rintro ⟨j,h⟩
      exact apart j i h
    change Function.extend fill extra F₀ (pin i)=_
    rw [Function.extend_apply' _ _ _ outside]
    exact pin.injective.extend_apply _ _ _
  · intro j
    exact fill.injective.extend_apply _ _ _

variable {a b c r : ℕ} {Q : Type*} [Fintype Q]

/-- The genuine retained baseline in one actual receiver spans all its
b*c coordinates. Each missing selected Spark predecessor pair is
supplied by ONE distinct unused true exterior radial mark, assigned the
same actual Y,Z vectors as that pair; additional K*ell exterior marks
fill the genuine quotient coordinates. The only budget is the literal
number of deleted predecessor directions plus the remaining quotient
cells, not an arbitrary projected rank. Q here consists ONLY of actual
retained D0 columns. -/
theorem retainedBaselineReceiverWitness2039 {ng np : ℕ}
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r) (g : Fin a)
    (marks : Fin ng⊕Fin np↪Fin r)
    (own : ∀i,owner (marks (.inl i))=g)
    (keep : Fin np→Fin np→Bool)
    (kept : ∀i j,keep i j=true→∃q:Q,l q=marks (.inr i) ∧ u q=marks (.inr j) ∧ next (owner (l q))=g)
    (ngb : ng≤b) (npb : np≤b) (cover : b-ng≤np) (fixedBound : ng+np≤c)
    (room : ng+np+(∑j:Fin np,(b-ng)-Fintype.card {i:Fin np//keep i j=true})+
        (c-(ng+np))*(b-ng)≤r) :
    ∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
      Function.Surjective (receiverBlock2039 (actualBaseline2039 owner next l u Y Z)
        (actualBaselineTag2039 owner next l) g).mulVec := by
  classical
  let K := b-ng
  let ell := c-(ng+np)
  choose e he using fun j:Fin np=>retainedSparkSelection2039 cover (fun i=>keep i j)
  let Missing := Σj:Fin np,{k:Fin K//keep (e j k) j=false}
  let Cells := Fin ell×Fin K
  let I := Missing⊕Cells
  have hc : Fintype.card I≤(∑j:Fin np,K-Fintype.card {i:Fin np//keep i j=true})+ell*K := by
    unfold I Missing Cells
    rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.add_le_add_right (Finset.sum_le_sum (fun j _=>he j)) _
  let pin : Fin (ng+np)↪Fin r := finSumFinEquiv.symm.toEmbedding.trans marks
  have hcap : ng+np+Fintype.card I≤Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    change Fintype.card I≤_ at hc
    change ng+np+(∑j:Fin np,K-Fintype.card {i:Fin np//keep i j=true})+ell*K≤r at room
    omega
  obtain ⟨fill,hfill⟩ := FAHall2039.fillOutsideSubset2039 pin hcap
  let placed : I↪Fin r := (Fintype.equivFin I).toEmbedding.trans fill
  have apart (x : I) (j : Fin (ng+np)) : placed x≠pin j := hfill (Fintype.equivFin I x) j
  obtain ⟨U,P,V,hU,hP,hV,hSpark,hFar⟩ := receiver_start2039 ngb npb
  let Zbase := standardRows2039 (ng+np) c fixedBound
  obtain ⟨Qm,hQ⟩ := Packet.quotient_split Zbase (standardRows_surj2039 (ng+np) c fixedBound)
  obtain ⟨LP,hLP⟩ := hP.lifted
  obtain ⟨LQ,hLQ⟩ := hQ.lifted
  let Ybase : Fin (ng+np)→Fin b→ℂ := fun j=>Sum.elim U V (finSumFinEquiv.symm j)
  let Zg : Matrix (Fin ng) (Fin c) ℂ := fun j=>Zbase (finSumFinEquiv (.inl j))
  let Zp : Matrix (Fin np) (Fin c) ℂ := fun j=>Zbase (finSumFinEquiv (.inr j))
  let Yextra : I→Fin b→ℂ := Sum.elim (fun x:Missing=>V (e x.1 x.2.val)) (fun x:Cells=>LP x.2)
  let Zextra : I→Fin c→ℂ := Sum.elim (fun x:Missing=>Zp x.1) (fun x:Cells=>LQ x.1)
  obtain ⟨Y,hybase,hyextra⟩ := extendTwoMarked2039 pin placed apart Ybase Yextra
  obtain ⟨Z,hzbase,hzextra⟩ := extendTwoMarked2039 pin placed apart Zbase Zextra
  have hyOwn (i : Fin ng) : Y (marks (.inl i))=U i := by
    have h:=hybase (finSumFinEquiv (.inl i))
    change Y (marks (finSumFinEquiv.symm (finSumFinEquiv (.inl i))))=
      Sum.elim U V (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hyPred (i : Fin np) : Y (marks (.inr i))=V i := by
    have h:=hybase (finSumFinEquiv (.inr i))
    change Y (marks (finSumFinEquiv.symm (finSumFinEquiv (.inr i))))=
      Sum.elim U V (finSumFinEquiv.symm (finSumFinEquiv (.inr i))) at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hzOwn (i : Fin ng) : Z (marks (.inl i))=Zg i := by
    have h:=hzbase (finSumFinEquiv (.inl i))
    change Z (marks (finSumFinEquiv.symm (finSumFinEquiv (.inl i))))=Zg i at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hzPred (i : Fin np) : Z (marks (.inr i))=Zp i := by
    have h:=hzbase (finSumFinEquiv (.inr i))
    change Z (marks (finSumFinEquiv.symm (finSumFinEquiv (.inr i))))=Zp i at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  let T := actualBaseline2039 owner next l u Y Z
  have ownY (i : Fin ng) (w : Fin c→ℂ) : Packet.box (Packet.axis g) (U i) w∈T.mulVecLin.range := by
    have h:=retainedBaselineOwnY2039 owner next l u Y Z (marks (.inl i)) w
    rw [own i,hyOwn i] at h
    exact h
  have ownZ (i : Fin ng) (v : Fin b→ℂ) : Packet.box (Packet.axis g) v (Zg i)∈T.mulVecLin.range := by
    have h:=retainedBaselineOwnZ2039 owner next l u Y Z (marks (.inl i)) v
    rw [own i,hzOwn i] at h
    exact h
  have selected (j : Fin np) (k : Fin K) :
      Packet.box (Packet.axis g) (V (e j k)) (Zp j)∈T.mulVecLin.range := by
    by_cases hk:keep (e j k) j=true
    · obtain ⟨q,hl,hu,hg⟩ := kept (e j k) j hk
      have h:=retainedBaselineNext2039 owner next l u Y Z q
      rw [hg,hl,hu,hyPred,hzPred] at h
      exact h
    · have hf:keep (e j k) j=false := Bool.eq_false_of_not_eq_true hk
      let x : I := .inl ⟨j,⟨k,hf⟩⟩
      have h:=retainedBaselineOrdinary2039 owner next l u Y Z (placed x) g
      have hy : Y (placed x)=V (e j k) := hyextra x
      have hz : Z (placed x)=Zp j := hzextra x
      rw [hy,hz] at h
      exact h
  have pred (i j : Fin np) : Packet.box (Packet.axis g) (V i) (Zp j)∈T.mulVecLin.range :=
    selectedSparkCover2039 T.mulVecLin.range g U V P hP hSpark (e j) (Zp j)
      (fun z=>ownY z _) (selected j) (V i)
  have hZall : (fun i j=>Sum.elim (fun t=>Zg t j) (fun t=>Zp t j) (finSumFinEquiv.symm i))=Zbase := by
    funext i j
    have he := finSumFinEquiv.apply_symm_apply i
    cases h:finSumFinEquiv.symm i with
    | inl t => change Zbase (finSumFinEquiv (.inl t)) j=Zbase i j; rw [←h,he]
    | inr t => change Zbase (finSumFinEquiv (.inr t)) j=Zbase i j; rw [←h,he]
  have hQ' : Packet.QuotientSplit
      (fun i j=>Sum.elim (fun t=>Zg t j) (fun t=>Zp t j) (finSumFinEquiv.symm i)) Qm := by
    rw [hZall]
    exact hQ
  obtain ⟨killY,killZ⟩ := baseline_kernels2039 T.mulVecLin.range g U V Zg Zp P Qm hP hQ' hFar cover ownY ownZ pred
  refine ⟨Y,Z,?_⟩
  apply receiver_of_true_seats2039 T (actualBaselineTag2039 owner next l) g
    (actualBaselineSupport2039 owner next l u Y Z) P Qm killY killZ hQ.lifted
    (fun _=>LP) (fun s _=>LQ s)
  · intro s k
    exact congrFun hLQ s
  · intro s
    rw [hLP]
    intro f
    exact ⟨f,by simp⟩
  · intro s k
    let x : I := .inr (s,k)
    have h:=retainedBaselineOrdinary2039 owner next l u Y Z (placed x) g
    have hy : Y (placed x)=LP k := hyextra x
    have hz : Z (placed x)=LQ s := hzextra x
    rw [hy,hz] at h
    exact h

#print axioms extendTwoMarked2039
#print axioms retainedBaselineReceiverWitness2039
end
end RectangularH3.FA2039S
