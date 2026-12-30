import QROriginalOwnedCoreV5_2039
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := instFintypeMarkPairArm_sharp699 a b r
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
  change (∑ t:Fin a×Fin b,MvPolynomial.eval u
    (qrFullOwnedPoly2039 mark dl yl dr yr (qrWeakIndex2039 peer ho e (.inl (i,j))) t)*z t)=0
  rcases h:e j with (bb|rr)|jj
  · have ix:qrWeakIndex2039 peer ho e (.inl (i,j))=.inl (i,bb):=by
      change (high_weak_owned_rows2227 peer ho) (.inl (i,e j))=_
      rw [h]
      rfl
    rw [ix]
    exact qrOwnerPoly_ann2039 mark i (dl i bb) (yl i bb) u z hz
  · have ix:qrWeakIndex2039 peer ho e (.inl (i,j))=.inr (.inl (rr,i)):=by
      change (high_weak_owned_rows2227 peer ho) (.inl (i,e j))=_
      rw [h]
      rfl
    rw [ix]
    exact qrOwnerPoly_ann2039 mark i (dr rr i) (yr rr i) u z hz
  · have ix:qrWeakIndex2039 peer ho e (.inl (i,j))=.inr (.inr ⟨(i,peer i jj),Ne.symm (ho i jj)⟩):=by
      change (high_weak_owned_rows2227 peer ho) (.inl (i,e j))=_
      rw [h]
      rfl
    rw [ix]
    exact qrSharedPoly_ann_first2039 mark i (peer i jj) u z hz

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
    change (φ u.1,u.2)=(φ v.1,v.2) at h
    have hi:φ u.1=φ v.1:=congrArg (fun z:HighRealRows2227 K R B×Fin (a*b-r)=>z.1) h
    have hj:u.2=v.2:=congrArg (fun z:HighRealRows2227 K R B×Fin (a*b-r)=>z.2) h
    exact Prod.ext (φ.injective hi) hj
  let Q := MvPolynomial.rename f q
  have hQ:Q≠0 := fun h=>hq ((rename_eq_zero_iff_of_injective q hf).mp h)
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

#print axioms qrWeakRows_ann2039
#print axioms qrOriginalOrbitToWeak2039
end
end RectangularH3.PaperPencil
