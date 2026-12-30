import SelectedActualFlexibleV4Core2039

/- SOURCE candidate. Uses exact original finite polynomial image theorem
   (base F selected); finite chart construction stays separate.
   A dense actual incidence must be covered by true polynomial charts.
   No rank/geometry asserted by the abstract cover lemma itself. -/
namespace FAHall2039
open MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem densePolynomialChartCount2039 {K C T P:Type}
    [Field K] [Fintype C] [Fintype T] [Fintype P]
    (S : Set (T→K)) (chart:C→T→MvPolynomial P K)
    (cover:∀x∈S,∃c:C,∃u:P→K,x=fun t=>MvPolynomial.eval u (chart c t))
    (dense:∀q:MvPolynomial T K,q≠0→∃x∈S,MvPolynomial.eval x q≠0):
    Fintype.card T≤Fintype.card P := by
  by_contra! small
  obtain ⟨q,nq,van⟩:=RectangularH3.SharedSpine.finite_polynomial_images_proper_monomial_count
    (I:=C) (S:=fun _=>P) (T:=T) (K:=K) (fun _=>small) chart
  obtain ⟨x,mem,ne⟩:=dense q nq
  obtain ⟨c,u,eq⟩:=cover x mem
  exact ne (eq.symm ▸ van c u)

abbrev QROverlapParam2039 (E p g d D k N B Q:ℕ) :=
  ((Fin (E-p)×Fin p) ⊕ (Fin k×Fin (p-g)×Fin g)) ⊕
  (((Fin N×Fin (E-g))⊕(Fin B×Fin (E-(2*g-d)))) ⊕ (Fin D×Fin Q))

abbrev QRCountOutput2039 (E p D N B:ℕ) :=
  (((Fin N⊕Fin B)×Fin E) ⊕ (Fin D×(Fin p→Fin E)))

/-- Exact cardinal identity solving the dual-owner shared-cell count.
    Q is all Plucker index maps EXCEPT one normalized coordinate. -/
theorem qrOverlapCardInEq2039 {E p g d D k N B Q:ℕ}
    (pg:g≤p) (pe:p≤E) (dp:2*g-d≤E)
    (qcount:Fintype.card (Fin p→Fin E)=Q+1)
    (h:Fintype.card (QRCountOutput2039 E p D N B)≤
      Fintype.card (QROverlapParam2039 E p g d D k N B Q)):
    D+N*g+B*(2*g-d)≤p*(E-p)+k*g*(p-g) := by
  change Fintype.card (((Fin N⊕Fin B)×Fin E) ⊕ (Fin D×(Fin p→Fin E))) ≤
    Fintype.card (((Fin (E-p)×Fin p) ⊕ (Fin k×Fin (p-g)×Fin g)) ⊕
      (((Fin N×Fin (E-g))⊕(Fin B×Fin (E-(2*g-d)))) ⊕ (Fin D×Fin Q))) at h
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,qcount] at h
  have nh:N*(E-g)+N*g=N*E:=by rw [←Nat.mul_add,Nat.sub_add_cancel (pg.trans pe)]
  have bh:B*(E-(2*g-d))+B*(2*g-d)=B*E:=by rw [←Nat.mul_add,Nat.sub_add_cancel dp]
  have dh:D*Q+D=D*(Q+1):=by rw [Nat.mul_add,Nat.mul_one]
  have sum:(N+B)*E=N*E+B*E:=Nat.add_mul _ _ _
  have reorder:(E-p)*p=p*(E-p):=Nat.mul_comm _ _
  have reorder2:k*((p-g)*g)=k*g*(p-g):=by ring
  rw [sum,reorder,reorder2] at h
  omega

abbrev QRDomainParam2039 (E p m L D k R s Q:ℕ) :=
  ((Fin (E-p)×Fin p) ⊕ (Fin k×Fin (L-m)×Fin m)) ⊕
    (Fin (R*E-p*s) ⊕ (Fin D×Fin Q))

abbrev QRDomainOutput2039 (E p D R:ℕ) :=
  ((Fin R×Fin E) ⊕ (Fin D×(Fin p→Fin E)))

theorem qrDomainCardInEq2039 {E p m L D k R s Q:ℕ}
    (cap:p*s≤R*E) (qcount:Fintype.card (Fin p→Fin E)=Q+1)
    (h:Fintype.card (QRDomainOutput2039 E p D R)≤
      Fintype.card (QRDomainParam2039 E p m L D k R s Q)):
    D+p*s≤p*(E-p)+k*m*(L-m) := by
  change Fintype.card ((Fin R×Fin E) ⊕ (Fin D×(Fin p→Fin E)))≤
    Fintype.card (((Fin (E-p)×Fin p) ⊕ (Fin k×Fin (L-m)×Fin m)) ⊕
      (Fin (R*E-p*s) ⊕ (Fin D×Fin Q))) at h
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,qcount] at h
  have dh:D*Q+D=D*(Q+1):=by rw [Nat.mul_add,Nat.mul_one]
  have rh:R*E-p*s+p*s=R*E:=Nat.sub_add_cancel cap
  have reorder:(E-p)*p=p*(E-p):=Nat.mul_comm _ _
  have reorder2:k*((L-m)*m)=k*m*(L-m):=by ring
  rw [reorder,reorder2] at h
  omega

#print axioms densePolynomialChartCount2039
#print axioms qrOverlapCardInEq2039
#print axioms qrDomainCardInEq2039
end FAHall2039
