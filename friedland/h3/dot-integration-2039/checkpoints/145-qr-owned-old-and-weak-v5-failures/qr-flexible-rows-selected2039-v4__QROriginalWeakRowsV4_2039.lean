import QROriginalOwnedCoreV4_2039
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
def qrWeakIndex2039 {n:ℕ} {K R B J:Type}
    (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J) :
    ((K×Fin n)⊕Empty)↪HighRealRows2227 K R B :=
  (((Equiv.refl K).prodCongr e).sumCongr (Equiv.refl Empty)).toEmbedding.trans
    (high_weak_owned_rows2227 peer ho)

/-- This is the exact weak owner-annihilation condition used by
paper_full_physical_mark_seed_to_weak_rows, with the broad row polynomial. -/
theorem qrWeakRows_ann2039 {a b r n:ℕ} {K R B J O:Type}
    (mark:K→Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
    (u:QRRawS2039 a b r O→ℂ) (i:K) (j:Fin n)
    (z:(Fin a×Fin b)→ℂ) (hz:z∈paperRawPairK1716 (O:=O) (a:=a) (b:=b) (r:=r) u (mark i)) :
    let P:Matrix ((K×Fin n)⊕Empty) (Fin a×Fin b) (QRRawP2039 a b r O) :=
      (qrFullOwnedPoly2039 mark dl yl dr yr).submatrix (qrWeakIndex2039 peer ho e) id
    (P.map (MvPolynomial.eval u)).mulVec z (.inl (i,j))=0 := by
  dsimp only
  rcases h:e j with (bb|rr)|jj
  · simpa [qrWeakIndex2039,high_weak_owned_rows2227,h,qrFullOwnedPoly2039,
      Matrix.mulVec,dotProduct] using
      (qrOwnerPoly_ann2039 mark i (dl i bb) (yl i bb) u z hz)
  · simpa [qrWeakIndex2039,high_weak_owned_rows2227,h,qrFullOwnedPoly2039,
      Matrix.mulVec,dotProduct] using
      (qrOwnerPoly_ann2039 mark i (dr rr i) (yr rr i) u z hz)
  · simpa [qrWeakIndex2039,high_weak_owned_rows2227,h,qrFullOwnedPoly2039,
      Matrix.mulVec,dotProduct] using
      (qrSharedPoly_ann_first2039 mark i (peer i jj) u z hz)

/-- Exact weak seed as in the raw accepted paper B2 theorem, no stronger
common-dx or actual alias condition. -/
def QRWeakSeed2039 {a b c r n:ℕ} {K:Type} (mark:K→Fin r) : Prop :=
  ∀ q:MvPolynomial (((K×Fin n)⊕Empty)×Fin (a*b-r)) ℂ,q≠0→
  ∃ (P:Matrix ((K×Fin n)⊕Empty) (Fin a×Fin b) (QRRawP2039 a b r (Fin (r-c))))
    (v:QRRawS2039 a b r (Fin (r-c))→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
    (SharedSpine.highRadial2135 (a:=a) (b:=b) (r:=r) (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧
    Function.Injective N.mulVec ∧
    LinearMap.range N.mulVecLin =
      LinearMap.ker (SharedSpine.highRadial2135 (a:=a) (b:=b) (r:=r)
        (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
    MvPolynomial.eval (fun t=> ((P.map (MvPolynomial.eval v))*N) t.1 t.2) q≠0 ∧
    ∀ (u:QRRawS2039 a b r (Fin (r-c))→ℂ) (i:K) (j:Fin n)
      (z:(Fin a×Fin b)→ℂ), z∈paperRawPairK1716 (O:=Fin (r-c)) (a:=a) (b:=b) (r:=r) u (mark i) →
        (P.map (MvPolynomial.eval u)).mulVec z (.inl (i,j))=0

theorem qrOriginalOrbitToWeak2039 {a b c r n:ℕ} {K R B J:Type}
    [Fintype K] [Fintype R] [Fintype B] [Fintype J]
    (mark:K↪Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark) :
    QRWeakSeed2039 (a:=a) (b:=b) (c:=c) (n:=n) (fun i=>mark i) := by
  classical
  intro q hq
  let φ:=qrWeakIndex2039 peer ho e
  let f : ((K×Fin n)⊕Empty)×Fin (a*b-r)→
      HighRealRows2227 K R B×Fin (a*b-r) := fun t=>(φ t.1,t.2)
  have hf:Function.Injective f:=by
    intro u v h
    exact Prod.ext (φ.injective (congrArg Prod.fst h)) (congrArg Prod.snd h)
  let Q := MvPolynomial.rename f q
  have hQ:Q≠0 := by
    intro h
    apply hq
    apply MvPolynomial.eq_zero_of_forall_eval_eq_zero
    intro x
    let y := Function.extend f x (fun _=>0)
    have eq:y∘f=x:=funext fun i=>hf.extend_apply _ _ _
    have e0:=congrArg (MvPolynomial.eval y) h
    change MvPolynomial.eval y (MvPolynomial.rename f q)=0 at e0
    rw [MvPolynomial.eval_rename,eq] at e0
    exact e0
  obtain ⟨dl,yl,dr,yr,v,N,rank,inj,ker,nonzero⟩:=seed Q hQ
  let full:=qrFullOwnedPoly2039 (O:=Fin (r-c)) mark dl yl dr yr
  let P:=full.submatrix φ id
  refine ⟨P,v,N,rank,inj,ker,?_,?_⟩
  · change MvPolynomial.eval (fun t=>((full.map (MvPolynomial.eval v))*N) t.1 t.2)
      (MvPolynomial.rename f q)≠0 at nonzero
    rw [MvPolynomial.eval_rename] at nonzero
    have ev:(fun t=>((P.map (MvPolynomial.eval v))*N) t.1 t.2)=
        (fun t=>((full.map (MvPolynomial.eval v))*N) t.1 t.2)∘f := by
      funext t
      rfl
    rw [ev]
    exact nonzero
  · exact qrWeakRows_ann2039 mark peer ho e dl yl dr yr

/-- Original B2 conclusion through the existing exact weak theorem.
This is conditional on deriving the actual broad orbital record seed,
not on the stronger shared-dx full seed. -/
theorem qrOriginalOrbit_B2_2039 {a b c r n:ℕ} {K R B J:Type}
    [Fintype K] [Fintype R] [Fintype B] [Fintype J]
    (hr:0<r) (hab:r≤a*b) (hcr:c≤r) (hE:0<a*b-r)
    (bad:¬RectangularH3.GridSpan a b c r)
    (mark:K↪Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark) :
    ∃ mu p0 w p (mx:Fin (r+1)→ℕ),
      (∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
        ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu) ∧
      HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w ∧
      p0≤c ∧ w≤p ∧ p≤a*b-r ∧ p=a*b-r+r*w+r-mx 0 ∧
      (∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
        ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t) ∧
      (∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
        ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t) ∧
      1+r*w-c*p+(Fintype.card K*n)*(p-w)≤p*(a*b-r-p)+(Fintype.card K*w)*(p-w) := by
  simpa only [Fintype.card_fin] using
    (paper_original_expanded_B2_allq0323 hr hab hcr hE bad (fun i=>mark i)
    (qrOriginalOrbitToWeak2039 mark peer ho e seed))

#print axioms qrWeakRows_ann2039
#print axioms qrOriginalOrbitToWeak2039
#print axioms qrOriginalOrbit_B2_2039
end
end RectangularH3.PaperPencil
