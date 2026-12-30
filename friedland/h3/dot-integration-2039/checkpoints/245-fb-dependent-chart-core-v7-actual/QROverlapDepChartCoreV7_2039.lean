import SelectedActualFlexibleV4Core2039
import QRPhysicalRowPivotChartV2_2039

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

#print axioms qrGraphFrameRing_map2039
#print axioms denseDependentPolynomialChartCount2039
end
end FAHall2039
