import Actual683
import UpperCanonical193

/-!
SOURCE CANDIDATE: The original broad arm-preserving orbit feeds exactly
the accepted weak B2 row interface. Each private row may have its own
frozen two direction vectors; no common-dx strong alias bank asserted.
All project declarations below use the recovered original raw types.
No execution until the exact selected providers/import closure is ready.
-/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- One true polynomial left+right arm for one owner, with direction
constants chosen independently per private record row. Build from the
literal accepted alias formula itself, not a different raw factor map. -/
def qrOwnerPoly2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ) :
    (Fin a×Fin b)→HighP2135 a b r O :=
  fun t=>
    (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
      mark (fun _ _=>dy) (fun _=>dx)) (.inl (i,())) t+
    (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
      mark (fun _ _=>dy) (fun _=>dx)) (.inr (.inl ((),i))) t

/-- The actual marked cross cell is always the literal x_i⊗y_j. -/
def qrSharedPoly2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K) :
    (Fin a×Fin b)→HighP2135 a b r O :=
  (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
    mark (fun _ _=>0) (fun _=>0)) (.inr (.inr (i,j)))

/-- At the chosen physical raw evaluation this really is the general
owner arm, not just a formal family satisfying annihilation. -/
theorem qrOwnerPoly_eval2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ)
    (u:HighS2135 a b r O→ℂ) (t:Fin a×Fin b) :
    MvPolynomial.eval u (qrOwnerPoly2039 mark i dx dy t)=
      paperRawX1716 u (mark i) t.1*dy t.2+
      dx t.1*paperRawY1716 u (mark i) t.2 := by
  simp [qrOwnerPoly2039,high_true_arm_alias2227,paperRawX1716,paperRawY1716]

theorem qrSharedPoly_eval2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K) (u:HighS2135 a b r O→ℂ) (t:Fin a×Fin b) :
    MvPolynomial.eval u (qrSharedPoly2039 mark i j t)=
      paperRawX1716 u (mark i) t.1*paperRawY1716 u (mark j) t.2 := by
  simp [qrSharedPoly2039,high_true_arm_alias2227,paperRawX1716,paperRawY1716]

/-- Uniform annihilation at EVERY raw evaluation follows by adding the
two literal physical arm rows. No equality of frozen dx between owners
or records is required. -/
theorem qrOwnerPoly_ann2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ)
    (u:HighS2135 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 O a b r u (mark i)) :
    (∑ t, MvPolynomial.eval u (qrOwnerPoly2039 mark i dx dy t)*z t)=0 := by
  let C:= (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
    mark (fun _ _=>dy) (fun _=>dx)).map (MvPolynomial.eval u)
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>dy) (fun _=>dx) u i z hz
  have hL:C.mulVec z (.inl (i,()))=0 := h.1 ()
  have hR:C.mulVec z (.inr (.inl ((),i)))=0 := h.2.1 ()
  calc
    _ = C.mulVec z (.inl (i,()))+C.mulVec z (.inr (.inl ((),i))) := by
      simp [C,qrOwnerPoly2039,Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib]
    _ = 0 := by rw [hL,hR,add_zero]

theorem qrSharedPoly_ann_first2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K)
    (u:HighS2135 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 O a b r u (mark i)) :
    (∑ t,MvPolynomial.eval u (qrSharedPoly2039 mark i j t)*z t)=0 := by
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>0) (fun _=>0) u i z hz
  simpa [qrSharedPoly2039,Matrix.mulVec,dotProduct] using h.2.2.1 j

theorem qrSharedPoly_ann_second2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K)
    (u:HighS2135 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 O a b r u (mark j)) :
    (∑ t,MvPolynomial.eval u (qrSharedPoly2039 mark i j t)*z t)=0 := by
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>0) (fun _=>0) u j z hz
  simpa [qrSharedPoly2039,Matrix.mulVec,dotProduct] using h.2.2.2 i

/-- Full original broad record: each private row has its own two
coefficients; shared off-diagonal cells remain actual literal crosses. -/
def qrFullOwnedPoly2039 {a b r:ℕ} {K R B O:Type}
    (mark:K→Fin r)
    (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ) :
    Matrix (HighRealRows2227 K R B) (Fin a×Fin b) (HighP2135 a b r O) :=
  fun row t=>match row with
    | .inl ib => qrOwnerPoly2039 mark ib.1 (dl ib.1 ib.2) (yl ib.1 ib.2) t
    | .inr (.inl ri) => qrOwnerPoly2039 mark ri.2 (dr ri.1 ri.2) (yr ri.1 ri.2) t
    | .inr (.inr ij) => qrSharedPoly2039 mark ij.val.1 ij.val.2 t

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
    (u:HighS2135 a b r O→ℂ) (i:K) (j:Fin n)
    (z:(Fin a×Fin b)→ℂ) (hz:z∈paperRawPairK1716 O a b r u (mark i)) :
    let P:Matrix ((K×Fin n)⊕Empty) (Fin a×Fin b) (HighP2135 a b r O) :=
      (qrFullOwnedPoly2039 mark dl yl dr yr).submatrix (qrWeakIndex2039 peer ho e) id
    (P.map (MvPolynomial.eval u)).mulVec z (.inl(i,j))=0 := by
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

/-- The broad all-polynomial seed explicitly retains the actual radial
rank and common quotient N. This is the target to derive from the
original physical orbit; it is not asserted here for arbitrary formats. -/
def QROriginalOrbitSeed2039 {a b c r:ℕ} {K R B:Type}
    (mark:K↪Fin r) : Prop :=
  ∀ q:MvPolynomial (HighRealRows2227 K R B×Fin (a*b-r)) ℂ,q≠0→
  ∃ (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
    (v:HighS2135 a b r (Fin (r-c))→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
    (SharedSpine.highRadial2135 a b r (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧
    Function.Injective N.mulVec ∧
    LinearMap.range N.mulVecLin =
      LinearMap.ker (SharedSpine.highRadial2135 a b r
        (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
    MvPolynomial.eval (fun t=> (((qrFullOwnedPoly2039 mark dl yl dr yr).map
      (MvPolynomial.eval v))*N) t.1 t.2) q≠0

/-- Exact weak seed as in the raw accepted paper B2 theorem, no stronger
common-dx or actual alias condition. -/
def QRWeakSeed2039 {a b c r n:ℕ} {K:Type} (mark:K→Fin r) : Prop :=
  ∀ q:MvPolynomial (((K×Fin n)⊕Empty)×Fin (a*b-r)) ℂ,q≠0→
  ∃ (P:Matrix ((K×Fin n)⊕Empty) (Fin a×Fin b) (HighP2135 a b r (Fin (r-c))))
    (v:HighS2135 a b r (Fin (r-c))→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
    (SharedSpine.highRadial2135 a b r (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧
    Function.Injective N.mulVec ∧
    LinearMap.range N.mulVecLin =
      LinearMap.ker (SharedSpine.highRadial2135 a b r
        (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
    MvPolynomial.eval (fun t=> ((P.map (MvPolynomial.eval v))*N) t.1 t.2) q≠0 ∧
    ∀ (u:HighS2135 a b r (Fin (r-c))→ℂ) (i:K) (j:Fin n)
      (z:(Fin a×Fin b)→ℂ), z∈paperRawPairK1716 (Fin (r-c)) a b r u (mark i) →
        (P.map (MvPolynomial.eval u)).mulVec z (.inl(i,j))=0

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
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark) :=
  paper_original_expanded_B2_allq0323 hr hab hcr hE bad (fun i=>mark i)
    (qrOriginalOrbitToWeak2039 mark peer ho e seed)

#print axioms qrOwnerPoly_eval2039
#print axioms qrSharedPoly_eval2039
#print axioms qrOwnerPoly_ann2039
#print axioms qrSharedPoly_ann_first2039
#print axioms qrSharedPoly_ann_second2039
#print axioms qrWeakRows_ann2039
#print axioms qrOriginalOrbitToWeak2039
#print axioms qrOriginalOrbit_B2_2039
end RectangularH3.PaperPencil
