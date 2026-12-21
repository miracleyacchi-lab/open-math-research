import ThirdG9G2AllSpecialRaw0245
import ThirdG8OriginalPivotProjection0027

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
universe uI uJ
variable {K : Type*} {I : Type uI} {J : Type uJ} [Field K] [Fintype I] [Fintype J]

abbrev G9JoinedCoordinates0245 (s : ℕ) (I J : Type*) :=
  ((Fin s × I) ⊕ (Fin s × J)) ⊕ ((Fin 3 × I) ⊕ (Fin 2 × J))

def g9JoinedValues0245 {s : ℕ}
    (X : Fin s → I → K) (Y : Fin s → J → K) (V : Fin 3 → I → K) (W : Fin 2 → J → K) :
    G9JoinedCoordinates0245 s I J → K :=
  Sum.elim (Sum.elim (fun p => X p.1 p.2) (fun p => Y p.1 p.2))
    (Sum.elim (fun p => V p.1 p.2) (fun p => W p.1 p.2))

/-- Actual join of the ordinary occupied chart with the four-branch
bridge chart. The latter sees the very same localized rank matrix,
preserves every old ordinary variable, and is projected *together*
with the five new original blocks. The budget pays each special
coordinate once, through the actual finite chart size. -/
theorem g9_joined_occupied_projector0245 {B : Type*} (r s : ℕ)
    (hr : 2≤r) (hI : r≤Fintype.card I) (hJ : r≤Fintype.card J)
    (part : ℕ → B) (sel : ℕ → Prop)
    (hPay : ∀ (M : Matrix I J K) (X : Fin s → I → K) (Y : Fin s → J → K)
      (V : Fin 3 → I → K) (W : Fin 2 → J → K),
      M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y →
      (∀ i : Fin 3, dotProduct (V i) (M.mulVec (W 0))=0) →
      dotProduct (M.vecMul (V 2)) (W 1)=0 →
      ∀ (a : K), a≠0 → ∀ (row : Fin r ↪ I) (col : Fin r ↪ J) (cost : Fin s → ℕ),
        ((a • M).submatrix row col).det ≠ 0 →
        G8GuardedLedger2342 (a • M) row col part sel X Y cost →
        r*(Fintype.card I+Fintype.card J-r)-1 < (∑ j, cost j)+min 4 (r+1)) :
    let n := s*(Fintype.card I+Fintype.card J)+3*Fintype.card I+2*Fintype.card J
    ∃ (e : G9JoinedCoordinates0245 s I J ≃ Fin n)
      (P : MvPolynomial (Fin n) K), P ≠ 0 ∧
      ∀ (M : Matrix I J K) X Y V W,
        M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y →
        (∀ i : Fin 3, dotProduct (V i) (M.mulVec (W 0))=0) →
        dotProduct (M.vecMul (V 2)) (W 1)=0 →
        eval (g9JoinedValues0245 X Y V W ∘ e.symm) P = 0 := by
  classical
  dsimp only
  let n := s*(Fintype.card I+Fintype.card J)+3*Fintype.card I+2*Fintype.card J
  let Coord := G9JoinedCoordinates0245 s I J
  have hc : Fintype.card Coord = n := by
    simp [Coord,G9JoinedCoordinates0245,n,Nat.mul_add,Nat.add_assoc]
  let e : Coord ≃ Fin n := Fintype.equivFinOfCardEq hc
  obtain ⟨T,hT,F,hCover⟩ := g8_all_block_labels_guarded2342 (K := K) (I := I) (J := J)
    r (by omega) s part sel
  have hSpecial (c : T) := g2_special_all_raw_charts0245 (F c).raw.D (F c).raw.N r hr hI hJ
  choose G hSize hSpecialRead using hSpecial
  let Bound := {c : T × G2SpecialCode0245 I J r // (G c.1 c.2).n < n ∧ (G c.1 c.2).D ≠ 0}
  let _ : Fintype T := hT
  let hBound : Fintype Bound := Subtype.fintype _
  let m (c : Bound) := (G c.val.1 c.val.2).n
  let d (c : Bound) : MvPolynomial (Fin (m c)) K := (G c.val.1 c.val.2).D
  let u (c : Bound) (i : Fin n) : Localization.Away (d c) :=
    let F0 := (F c.val.1).raw
    let G0 := G c.val.1 c.val.2
    g9JoinedValues0245 (fun t i => G0.G (F0.X t i)) (fun t j => G0.G (F0.Y t j))
      G0.X G0.Y (e.symm i)
  obtain ⟨P,hP,hProj⟩ := @donor_finite_chart_projection K _ Bound hBound n
    m (fun c => c.property.1) d (fun c => c.property.2) u
  refine ⟨e,P,hP,?_⟩
  intro M X Y V W hRank hD hS hT h4
  obtain ⟨c,a,ha,hRead,cost,hLedger,hCount⟩ := hCover M X Y hRank hD hS
  obtain ⟨z,hz,hN,hX,hY⟩ := hRead
  let f := g7PathEval (F c).raw.D z hz
  have hPivot : ((a • M).submatrix (F c).row (F c).col).det ≠ 0 := by
    rw [← hN]
    change (f.mapMatrix ((F c).raw.N.submatrix (F c).row (F c).col)).det ≠ 0
    rw [← f.map_det]
    exact isUnit_iff_ne_zero.mp ((F c).hp.map f)
  have hNR : ((F c).raw.N.map f).rank = r := by
    rw [hN,Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero ha),hRank]
  have hNT (i : Fin 3) : dotProduct (V i) (((F c).raw.N.map f).mulVec (W 0)) = 0 := by
    rw [hN,Matrix.smul_mulVec,dotProduct_smul,hT,smul_zero]
  have hN4 : dotProduct (((F c).raw.N.map f).vecMul (V 2)) (W 1) = 0 := by
    rw [hN,Matrix.vecMul_smul,smul_dotProduct,h4,smul_zero]
  obtain ⟨q,w,hw,hBase,hV,hW⟩ := hSpecialRead c z hz V W hNR hNT hN4
  have hb := hPay M X Y V W hRank hD hS hT h4 a ha (F c).row (F c).col cost hPivot hLedger
  have hm : (G c q).n < n := by
    have hh := hSize c q
    dsimp [n]
    omega
  have hd : (G c q).D ≠ 0 := by
    intro he
    apply hw
    rw [he,map_zero]
  let b : Bound := ⟨(c,q),hm,hd⟩
  have hPhysical : (fun i => g7PathEval (d b) w hw (u b i)) =
      g9JoinedValues0245 X Y V W ∘ e.symm := by
    funext i
    change g7PathEval (G c q).D w hw _ = g9JoinedValues0245 X Y V W (e.symm i)
    dsimp [u,b,g9JoinedValues0245]
    rcases he : e.symm i with (p|p)|(p|p)
    · exact (hBase ((F c).raw.X p.1 p.2)).trans (congrFun (hX p.1) p.2)
    · exact (hBase ((F c).raw.Y p.1 p.2)).trans (congrFun (hY p.1) p.2)
    · exact congrFun (hV p.1) p.2
    · exact congrFun (hW p.1) p.2
  have h := hProj b w hw
  change eval (fun j => g7PathEval (d b) w hw (u b j)) P = 0 at h
  rwa [hPhysical] at h

#print axioms g9_joined_occupied_projector0245
end RectangularH3.ThirdG9
