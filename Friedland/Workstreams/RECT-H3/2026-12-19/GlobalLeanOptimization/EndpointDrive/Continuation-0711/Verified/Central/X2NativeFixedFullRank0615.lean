import X2NativeFixedBasicRank0534
namespace RectangularH3.X2
noncomputable section
open MvPolynomial Matrix Module Submodule RectangularH3.X1
variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
  [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype J]
local notation "Marks[" i "," j "]" => coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j
local notation "Coord" => Coord0245 G I₀ J₀ B Q T W WP WC

/-- The additional columns are exactly the old literal extra sites,
not their free-third enlargement. -/
def nativeFixedFullMat0615 (R : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) (se : Finset (Σu,Q u⊕T u)) :
    Matrix (I×J) ((Marks[i,j] ⊕ s)⊕se) K :=
  fun r c => c.elim (nativeFixedBasicMat0534 R i j s r)
    (fun l=>ordinary0134 (R.donor l.val.1) (.inr l.val.2) r)

noncomputable def nativeFixedFullPoly0615
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (s : Finset (rawBasic0134 (B:=B))) (se : Finset (Σu,Q u⊕T u)) :
    Matrix (I×J) ((Marks[i,j] ⊕ s)⊕se) (MvPolynomial Coord K) := by
  classical
  let A := nativeProjectedPolynomial0245 (W:=W) (WP:=WP) (WC:=WC) g p SY SZ
  exact fun r c => c.elim (nativeFixedBasicPoly0534 g p i j SY SZ s r)
    (fun l=>(A.donor l.val.1).y (.inr l.val.2) r.1*(A.donor l.val.1).z (.inr l.val.2) r.2)

theorem native_fixed_full_rank_read0615
    (x : Coord→K) (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 (decodeNative0203 x) g p SY SZ)
    (hY : eval x (nativeYDen0245 g SY)≠0) (hZ : eval x (nativeZDen0245 g p SZ)≠0)
    (s : Finset (rawBasic0134 (B:=B))) (se : Finset (Σu,Q u⊕T u)) :
    ((nativeFixedFullPoly0615 g p i j SY SZ s se).map (eval x)).rank =
      (nativeFixedFullMat0615 (normalizedPhysicalRow0203 (decodeNative0203 x) g p SY SZ h) i j s se).rank := by
  classical
  let R := normalizedPhysicalRow0203 (decodeNative0203 x) g p SY SZ h
  let A := nativeProjectedPolynomial0245 (W:=W) (WP:=WP) (WC:=WC) g p SY SZ
  let dy := eval x (nativeYDen0245 g SY)
  let dz := eval x (nativeZDen0245 g p SZ)
  have hRead : A.evalRecord0203 x=R.scaleFactors0245 dy dz :=
    eval_native_projected_polynomial0245 x g p SY SZ h hY hZ
  have hi : Function.Injective ((A.donor i).evalAt x).slope := by
    simpa [A,nativeProjectedPolynomial0245,LiteralDonor0134.evalAt,decodeNative0203]
      using h.slopeDistinct i
  have hj : Function.Injective ((A.donor j).evalAt x).slope := by
    simpa [A,nativeProjectedPolynomial0245,LiteralDonor0134.evalAt,decodeNative0203]
      using h.slopeDistinct j
  have ha : ∀l:B j,((A.donor j).evalAt x).slope (.inl l)≠eval x (A.anchor j) := by
    simpa [A,nativeProjectedPolynomial0245,LiteralDonor0134.evalAt,decodeNative0203]
      using h.anchorOffBasic j
  let d : (Marks[i,j] ⊕ s)⊕se→K := Sum.elim (Sum.elim
    (fun l=>eval x (actualH0MarkNumerator0203 A i j ∅ (.inl l)).2*(dy*dz))
    (fun _=>dy*dz)) (fun _=>dy*dz)
  apply rank_eq_of_nonzero_column_scale0203 _ _ d
  · rintro ((l|l)|l)
    · exact mul_ne_zero (actual_h0_mark_numerator_readback0203 A x i j ∅ hi hj ha (.inl l)).1
        (mul_ne_zero hY hZ)
    · exact mul_ne_zero hY hZ
    · exact mul_ne_zero hY hZ
  · rintro ((l|l)|l)
    · funext r
      have hl := (actual_h0_mark_numerator_readback0203 A x i j ∅ hi hj ha (.inl l)).2 r
      change eval x ((actualH0MarkNumerator0203 A i j ∅ (.inl l)).1 r) =
        eval x (actualH0MarkNumerator0203 A i j ∅ (.inl l)).2*(A.evalRecord0203 x).core i j l r at hl
      change eval x ((actualH0MarkNumerator0203 A i j ∅ (.inl l)).1 r) =
        (eval x (actualH0MarkNumerator0203 A i j ∅ (.inl l)).2*(dy*dz))*R.core i j l r
      rw [hl,hRead,core_scale_factors0245]
      ring
    · funext r
      change eval x ((A.donor l.val.1).y (.inl l.val.2) r.1*(A.donor l.val.1).z (.inl l.val.2) r.2) =
        (dy*dz)*ordinary0134 (R.donor l.val.1) (.inl l.val.2) r
      rw [map_mul]
      change ordinary0134 ((A.evalRecord0203 x).donor l.val.1) (.inl l.val.2) r = _ 
      rw [hRead]
      exact ordinary_scale_yz0203 (R.donor l.val.1) dy dz _ r

    · funext r
      change eval x ((A.donor l.val.1).y (.inr l.val.2) r.1*(A.donor l.val.1).z (.inr l.val.2) r.2) =
        (dy*dz)*ordinary0134 (R.donor l.val.1) (.inr l.val.2) r
      rw [map_mul]
      change ordinary0134 ((A.evalRecord0203 x).donor l.val.1) (.inr l.val.2) r = _ 
      rw [hRead]
      exact ordinary_scale_yz0203 (R.donor l.val.1) dy dz _ r

omit [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)] in
theorem native_fixed_full_rank_iff0615
    (R : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) (se : Finset (Σu,Q u⊕T u)) :
    (nativeFixedFullMat0615 R i j s se).rank=Fintype.card I*Fintype.card J ↔
      span K (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
      span K (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤ := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  have hS : span K (Set.range (nativeFixedFullMat0615 R i j s se).col) =
      span K (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
      span K (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      cases l with
      | inl l => exact (show span K (Set.range (nativeFixedBasicMat0534 R i j s).col) ≤ _ from le_sup_left) (Submodule.subset_span ⟨l,rfl⟩)
      | inr l => exact (show span K (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2))) ≤ _ from le_sup_right) (Submodule.subset_span ⟨l,rfl⟩)
    · apply sup_le <;> apply Submodule.span_le.mpr
      · rintro _ ⟨l,rfl⟩
        exact Submodule.subset_span ⟨.inl l,rfl⟩
      · rintro _ ⟨l,rfl⟩
        exact Submodule.subset_span ⟨.inr l,rfl⟩
  have hDim : finrank K (I×J→K)=Fintype.card I*Fintype.card J := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod]
  rw [hS,←hDim]
  constructor
  · intro hd
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,hd]
  · intro hd
    rw [hd,finrank_top]
#print axioms native_fixed_full_rank_read0615
#print axioms native_fixed_full_rank_iff0615
end
end RectangularH3.X2
