import SelectedActualFlexibleV4Core2039
import QRPhysicalRowPivotChart2039

/- SOURCE ONLY: shared row overlap dimensions need not agree after
   actual same-fibre lambda movement. Index them by a FINITE shape.
   The free-variable types depend on this shape, and are bounded by
   the true SUM of ordered-pair overlap dimensions, not a uniform cap.
   No variables for selecting a shape or for inverse determinants. -/
namespace FAHall2039
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000

/-- Output coordinates are actual full rows and original Plucker-form coordinates.
    The earlier fixed-d chart count lemmas are not needed. -/
abbrev QRCountOutput2039 (E p D N B:ℕ) :=
  (((Fin N⊕Fin B)×Fin E) ⊕ (Fin D×(Fin p→Fin E)))

/-- Generic normalized graph frame; specializes to old concrete
    paperGraphFrame1442 under exact formula. -/
def qrGraphFrameRing2039 {R E H Z:Type*} [CommRing R] [DecidableEq H]
    (e:H⊕Z≃E) (B:Matrix Z H R) : Matrix E H R :=
  fun i h=>match e.symm i with
    | .inl j=>if j=h then 1 else 0
    | .inr z=>B z h

theorem qrGraphFrameRing_map2039 {R S E H Z:Type*}
    [CommRing R] [CommRing S] [DecidableEq H]
    (f:R→+*S) (e:H⊕Z≃E) (B:Matrix Z H R) :
    (qrGraphFrameRing2039 e B).map f=qrGraphFrameRing2039 e (B.map f):=by
  ext i h
  rcases e':e.symm i with j|z
  · by_cases j' : j=h <;> simp [qrGraphFrameRing2039,e',j']
  · simp [qrGraphFrameRing2039,e']

theorem denseDependentPolynomialChartCount2039 {K C T:Type}
    [Field K] [Fintype C] [Fintype T]
    (P:C→Type) [∀ c,Fintype (P c)]
    (S:Set (T→K)) (chart:∀c,T→MvPolynomial (P c) K)
    (cover:∀x∈S,∃c:C,∃u:P c→K,x=fun t=>MvPolynomial.eval u (chart c t))
    (dense:∀q:MvPolynomial T K,q≠0→∃x∈S,MvPolynomial.eval x q≠0):
    ∃c:C,Fintype.card T≤Fintype.card (P c) := by
  by_contra! deficit
  obtain ⟨q,nq,van⟩:=RectangularH3.SharedSpine.finite_polynomial_images_proper_monomial_count
    (I:=C) (S:=P) (T:=T) (K:=K) deficit chart
  obtain ⟨x,mem,ne⟩:=dense q nq
  obtain ⟨c,u,eq⟩:=cover x mem
  exact ne (eq.symm ▸ van c u)

abbrev QROverlapDims2039 (E g B cap:ℕ) :=
  {d:Fin B→Fin (g+1) // (∀r,2*g-(d r).val≤E) ∧ ∑r,(d r).val≤cap}

abbrev QROverlapDepParam2039 (E p g D k N B Q cap:ℕ)
    (d:QROverlapDims2039 E g B cap) :=
  ((Fin (E-p)×Fin p) ⊕ (Fin k×Fin (p-g)×Fin g)) ⊕
  (((Fin N×Fin (E-g)) ⊕ (Σ r:Fin B,Fin (E-(2*g-(d.val r).val)))) ⊕ (Fin D×Fin Q))

abbrev QROverlapDepShape2039 (E p g k N B Q cap:ℕ) :=
  Σ d:QROverlapDims2039 E g B cap,
  ((Fin p⊕Fin (E-p))≃Fin E) ×
  (Fin k→((Fin g⊕Fin (p-g))≃Fin p)) ×
  (Fin N→((Fin g⊕Fin (E-g))≃Fin E)) ×
  (∀r:Fin B,((Fin (2*g-(d.val r).val)⊕Fin (E-(2*g-(d.val r).val)))≃Fin E)) ×
  (∀r:Fin B,Fin (2*g-(d.val r).val)→(Fin g⊕Fin g)) ×
  ((Unit⊕Fin Q)≃(Fin p→Fin E))

/-- Explicit numeric/ring chart; the polynomial chart uses exactly X as
its coordinate assignment. -/
def qrOverlapDepRecordChart2039 {K:Type} [CommRing K] {E p g D k N B Q cap:ℕ}
    (own:Fin N→Fin k) (left right:Fin B→Fin k)
    (shape:QROverlapDepShape2039 E p g k N B Q cap)
    (u:QROverlapDepParam2039 E p g D k N B Q cap shape.1→K) :
    QRCountOutput2039 E p D N B→K := by
  classical
  let d:=shape.1
  rcases shape.2 with ⟨e,f,ep,es,sel,le⟩
  let Zvars : Fin (E-p)→Fin p→K:=fun z h=>u (.inl (.inl (z,h)))
  let F : Matrix (Fin E) (Fin p) K := qrGraphFrameRing2039 e Zvars
  let C (i:Fin k) : Matrix (Fin E) (Fin g) K :=
    F * qrGraphFrameRing2039 (f i) (fun z h=>u (.inl (.inr (i,z,h))))
  let Pr (r:Fin N) : Matrix (Fin E) Unit K :=
    splitRowChart2039 (ep r) (C (own r)).transpose
      (fun j _=>u (.inr (.inl (.inl (r,j)))))
  let J (r:Fin B) : Matrix (Fin (2*g-(d.val r).val)) (Fin E) K :=
    fun j i=>match sel r j with
      | .inl u=>C (left r) i u
      | .inr v=>C (right r) i v
  let Sh (r:Fin B) : Matrix (Fin E) Unit K :=
    splitRowChart2039 (es r) (J r)
      (fun j _=>u (.inr (.inl (.inr ⟨r,j⟩))))
  exact Sum.elim
    (fun t=>match t.1 with
      | .inl r=>Pr r t.2 ()
      | .inr r=>Sh r t.2 ())
    (fun t=>RectangularH3.PaperPencil.paperLambdaChart1442 e Zvars le
      (fun q=>u (.inr (.inr (t.1,q)))) t.2)

def qrOverlapDepChart2039 {E p g D k N B Q cap:ℕ}
    (own:Fin N→Fin k) (left right:Fin B→Fin k)
    (shape:QROverlapDepShape2039 E p g k N B Q cap) :
    QRCountOutput2039 E p D N B→MvPolynomial (QROverlapDepParam2039 E p g D k N B Q cap shape.1) ℂ :=
  qrOverlapDepRecordChart2039 own left right shape MvPolynomial.X

/-- Exact ring-map evaluation of the two normalized subspace frames,
    each actual row pivot and the original λ chart. -/
theorem qrOverlapDepChart_eval2039 {E p g D k N B Q cap:ℕ}
    (own:Fin N→Fin k) (left right:Fin B→Fin k)
    (shape:QROverlapDepShape2039 E p g k N B Q cap)
    (u:QROverlapDepParam2039 E p g D k N B Q cap shape.1→ℂ) (t:QRCountOutput2039 E p D N B):
    MvPolynomial.eval u (qrOverlapDepChart2039 own left right shape t)=
      qrOverlapDepRecordChart2039 own left right shape u t := by
  classical
  rcases shape with ⟨d,e,f,ep,es,sel,le⟩
  let Vars:=QROverlapDepParam2039 E p g D k N B Q cap d
  let poly:=MvPolynomial Vars ℂ
  let ev:poly→+*ℂ:=MvPolynomial.eval u
  let Fp:Matrix (Fin E) (Fin p) poly:=qrGraphFrameRing2039 e (fun z h=>X (.inl (.inl (z,h))))
  let Fn:Matrix (Fin E) (Fin p) ℂ:=qrGraphFrameRing2039 e (fun z h=>u (.inl (.inl (z,h))))
  let Cp (i:Fin k):Matrix (Fin E) (Fin g) poly:=Fp*qrGraphFrameRing2039 (f i) (fun z h=>X (.inl (.inr (i,z,h))))
  let Cn (i:Fin k):Matrix (Fin E) (Fin g) ℂ:=Fn*qrGraphFrameRing2039 (f i) (fun z h=>u (.inl (.inr (i,z,h))))
  have ef:Fp.map ev=Fn:=by
    unfold Fp Fn
    rw [qrGraphFrameRing_map2039]
    congr 1
    ext z h
    exact MvPolynomial.eval_X _ _
  have ec (i:Fin k):(Cp i).map ev=Cn i:=by
    let Gp:Matrix (Fin p) (Fin g) poly:=qrGraphFrameRing2039 (f i) (fun z h=>X (.inl (.inr (i,z,h))))
    let Gn:Matrix (Fin p) (Fin g) ℂ:=qrGraphFrameRing2039 (f i) (fun z h=>u (.inl (.inr (i,z,h))))
    have eg:Gp.map ev=Gn:=by
      unfold Gp Gn
      rw [qrGraphFrameRing_map2039]
      congr 1
      ext z h
      exact MvPolynomial.eval_X _ _
    change (Fp*Gp).map ev=Fn*Gn
    have em:(Fp*Gp).map ev=(Fp.map ev)*(Gp.map ev):=by
      ext x y
      simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
    rw [em,ef,eg]
  rcases t with (⟨r,z⟩|⟨d0,s⟩)
  · rcases r with r|r
    · let Yp:Matrix (Fin (E-g)) Unit poly:=fun j _=>X (.inr (.inl (.inl (r,j))))
      let Yn:Matrix (Fin (E-g)) Unit ℂ:=fun j _=>u (.inr (.inl (.inl (r,j))))
      change ev (splitRowChart2039 (ep r) (Cp (own r)).transpose Yp z ())=
        splitRowChart2039 (ep r) (Cn (own r)).transpose Yn z ()
      have ey:Yp.map ev=Yn:=by ext j t;exact MvPolynomial.eval_X _ _
      have et:((Cp (own r)).transpose).map ev=(Cn (own r)).transpose:=by
        change ((Cp (own r)).map ev).transpose=_
        rw [ec]
      have h:=splitRowChart_map2039 ev (ep r) (Cp (own r)).transpose Yp
      rw [et,ey] at h
      exact congrFun (congrFun h z) ()
    · let Jp:Matrix (Fin (2*g-(d.val r).val)) (Fin E) poly:=fun j i=>match sel r j with
        | .inl a=>Cp (left r) i a
        | .inr b=>Cp (right r) i b
      let Jn:Matrix (Fin (2*g-(d.val r).val)) (Fin E) ℂ:=fun j i=>match sel r j with
        | .inl a=>Cn (left r) i a
        | .inr b=>Cn (right r) i b
      let Yp:Matrix (Fin (E-(2*g-(d.val r).val))) Unit poly:=fun j _=>X (.inr (.inl (.inr ⟨r,j⟩)))
      let Yn:Matrix (Fin (E-(2*g-(d.val r).val))) Unit ℂ:=fun j _=>u (.inr (.inl (.inr ⟨r,j⟩)))
      change ev (splitRowChart2039 (es r) Jp Yp z ())=splitRowChart2039 (es r) Jn Yn z ()
      have ey:Yp.map ev=Yn:=by ext j t;exact MvPolynomial.eval_X _ _
      have ej:Jp.map ev=Jn:=by
        ext j i
        rcases h:sel r j with a|b
        · simpa only [Jp,Jn,Matrix.map_apply,h] using congrFun (congrFun (ec (left r)) i) a
        · simpa only [Jp,Jn,Matrix.map_apply,h] using congrFun (congrFun (ec (right r)) i) b
      have h:=splitRowChart_map2039 ev (es r) Jp Yp
      rw [ej,ey] at h
      exact congrFun (congrFun h z) ()
  · change ev (RectangularH3.PaperPencil.paperLambdaChart1442 e
      (fun z h=>X (.inl (.inl (z,h)))) le (fun q=>X (.inr (.inr (d0,q)))) s)=_
    rw [RectangularH3.PaperPencil.paperLambdaChart_eval1442]
    simp only [MvPolynomial.eval_X]
    rfl

/-- For any actual finite dimension shape covered by the original
    polynomial-image theorem, the same total bound follows. -/
theorem qrOverlapDepCardInEq2039 {E p g D k N B Q cap:ℕ}
    (d:QROverlapDims2039 E g B cap)
    (pg:g≤p) (pe:p≤E)
    (qcount:Fintype.card (Fin p→Fin E)=Q+1)
    (h:Fintype.card (QRCountOutput2039 E p D N B)≤
      Fintype.card (QROverlapDepParam2039 E p g D k N B Q cap d)):
    D+N*g+B*(2*g)≤p*(E-p)+k*g*(p-g)+cap := by
  classical
  change Fintype.card (((Fin N⊕Fin B)×Fin E) ⊕ (Fin D×(Fin p→Fin E))) ≤
    Fintype.card (((Fin (E-p)×Fin p) ⊕ (Fin k×Fin (p-g)×Fin g)) ⊕
      (((Fin N×Fin (E-g))⊕(Σ r:Fin B,Fin (E-(2*g-(d.val r).val)))) ⊕ (Fin D×Fin Q))) at h
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,qcount] at h
  have hfree : (∑r:Fin B,(E-(2*g-(d.val r).val)))+B*(2*g)=B*E+∑r:Fin B,(d.val r).val :=by
    have each (r:Fin B):E-(2*g-(d.val r).val)+2*g=E+(d.val r).val:=by
      have aa:2*g-(d.val r).val≤E:=d.property.1 r
      have bb:(d.val r).val≤2*g:=by have cc:=(d.val r).isLt;omega
      omega
    have hh:=Finset.sum_congr (s:=Finset.univ) rfl (fun r (_hr: r∈Finset.univ)=>each r)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact hh
  have capSum:=d.property.2
  have nh:N*(E-g)+N*g=N*E:=by rw [←Nat.mul_add,Nat.sub_add_cancel (pg.trans pe)]
  have dh:D*Q+D=D*(Q+1):=by rw [Nat.mul_add,Nat.mul_one]
  have sum:(N+B)*E=N*E+B*E:=Nat.add_mul _ _ _
  have reorder:(E-p)*p=p*(E-p):=Nat.mul_comm _ _
  have reorder2:k*((p-g)*g)=k*g*(p-g):=by ring
  rw [sum,reorder,reorder2] at h
  omega

/-- The required global rank/count conclusion, conditional ONLY on an
    actual dense incidence covered by the explicit finite charts. -/
theorem qrOverlapDepCount2039 {E p g D k N B Q cap:ℕ}
    (own:Fin N→Fin k) (left right:Fin B→Fin k)
    (S:Set (QRCountOutput2039 E p D N B→ℂ))
    (covers:∀x∈S,∃shape:QROverlapDepShape2039 E p g k N B Q cap,
      ∃u:QROverlapDepParam2039 E p g D k N B Q cap shape.1→ℂ,
      x=fun t=>MvPolynomial.eval u (qrOverlapDepChart2039 own left right shape t))
    (dense:∀q:MvPolynomial (QRCountOutput2039 E p D N B) ℂ,q≠0→∃x∈S,MvPolynomial.eval x q≠0)
    (pg:g≤p) (pe:p≤E) (qcount:Fintype.card (Fin p→Fin E)=Q+1) :
    D+N*g+B*(2*g)≤p*(E-p)+k*g*(p-g)+cap := by
  classical
  letI:Fintype (QROverlapDepShape2039 E p g k N B Q cap):=Fintype.ofFinite _
  obtain ⟨c,good⟩:=denseDependentPolynomialChartCount2039
    (fun c:QROverlapDepShape2039 E p g k N B Q cap=>QROverlapDepParam2039 E p g D k N B Q cap c.1)
    S (qrOverlapDepChart2039 own left right) covers dense
  exact qrOverlapDepCardInEq2039 c.1 pg pe qcount good

#print axioms qrGraphFrameRing_map2039
#print axioms qrOverlapDepChart_eval2039
#print axioms denseDependentPolynomialChartCount2039
#print axioms qrOverlapDepCardInEq2039
#print axioms qrOverlapDepCount2039
end
end FAHall2039
