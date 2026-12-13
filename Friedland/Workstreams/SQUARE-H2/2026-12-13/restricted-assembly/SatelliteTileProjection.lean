import ResearchVerification.Friedland.SquareH2.SatelliteRestrictedProviders
import ResearchVerification.Friedland.SquareH2.SatelliteSquareSupport

/-! Project the already certified jet tiles to the literal sectors
of the full square matrix. The artificial anchor filler columns
are removed, not counted as additional tangent directions.
The only loss from deleting anchor rows is their exact dimension. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteTileProjection

open SatelliteRestrictedProviders

open Matrix SatelliteJetTemplates SatelliteJetPrefixApplication
open scoped BigOperators Classical

section Projection

variable {I U : Type} [Fintype I] [Fintype U]

noncomputable def restrict (p : I → Prop) :
    (I → ℂ) →ₗ[ℂ] ({i : I // p i} → ℂ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Deleting rows loses no more than the number of deleted rows.
Use rank-nullity on the actual image and inject its projection
kernel into the omitted coordinate space. -/
theorem rank_delete_rows (M : Matrix I U ℂ) (p : I → Prop)
    [DecidablePred p] :
    M.rank ≤ (M.submatrix (fun i : {i : I // p i} => i.val) id).rank+
      Fintype.card {i : I // ¬p i} := by
  classical
  let W := LinearMap.range M.mulVecLin
  let N := M.submatrix (fun i : {i : I // p i} => i.val) id
  let f : W →ₗ[ℂ] ({i : I // p i} → ℂ) := (restrict p).comp W.subtype
  have hf : LinearMap.range f=LinearMap.range N.mulVecLin := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨v,hv⟩ := w.property
      refine ⟨v,?_⟩
      funext i
      change N.mulVec v i=w.val i.val
      have H := congrFun hv i.val
      simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,N,
        Matrix.submatrix_apply,id_eq] using H
    · rintro ⟨v,rfl⟩
      refine ⟨⟨M.mulVecLin v,⟨v,rfl⟩⟩,?_⟩
      funext i
      rfl
  let K := LinearMap.ker f
  let g : K →ₗ[ℂ] ({i : I // ¬p i} → ℂ) :=
    ((restrict (fun i => ¬p i)).comp W.subtype).comp K.subtype
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : p i
    · have hx := congrFun (LinearMap.mem_ker.mp x.property) ⟨i,hi⟩
      have hy := congrFun (LinearMap.mem_ker.mp y.property) ⟨i,hi⟩
      change x.val.val i=0 at hx
      change y.val.val i=0 at hy
      exact hx.trans hy.symm
    · exact congrFun h ⟨i,hi⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_fintype_fun_eq_card] at hd
  have H := f.finrank_range_add_finrank_ker
  rw [hf] at H
  change N.rank+Module.finrank ℂ K=M.rank at H
  exact H.symm.le.trans (Nat.add_le_add_left hd _)

/-- Zero columns do not contribute any dimension to the actual
column span, regardless of the size of their index set. -/
theorem rank_delete_zero_columns (M : Matrix I U ℂ) (p : U → Prop)
    [DecidablePred p] (hz : ∀ u,¬p u → ∀ i,M i u=0) :
    (M.submatrix id (fun u : {u : U // p u} => u.val)).rank=M.rank := by
  classical
  apply le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro w ⟨u,rfl⟩
  by_cases hu : p u
  · exact Submodule.subset_span ⟨⟨u,hu⟩,rfl⟩
  · have h : M.col u=0 := by
      funext i
      exact hz u hu i
    rw [h]
    exact Submodule.zero_mem _

end Projection

variable {h t j e f p : ℕ}

def AnchorRow (q : Row h j e) : Prop :=
  q.2.1.val < h ∧ q.2.2.val < h

instance : DecidablePred (AnchorRow (h:=h) (j:=j) (e:=e)) := by
  intro q
  unfold AnchorRow
  infer_instance

def anchorEquiv (h j e : ℕ) :
    (Fin 3 × Fin h × Fin h) ≃ {q : Row h j e // AnchorRow q} where
  toFun q := ⟨(q.1,Fin.castLE (by dsimp [b]; omega : h ≤ b h j) q.2.1,
    Fin.castLE (by dsimp [b,c]; omega : h ≤ c h j e) q.2.2),q.2.1.isLt,q.2.2.isLt⟩
  invFun q := (q.val.1,⟨q.val.2.1.val,q.property.1⟩,
    ⟨q.val.2.2.val,q.property.2⟩)
  left_inv := by rintro ⟨l,i,k⟩; rfl
  right_inv := by rintro ⟨⟨l,i,k⟩,hq⟩; apply Subtype.ext; rfl

theorem anchor_card (h j e : ℕ) :
    Fintype.card {q : Row h j e // AnchorRow q}=3*h*h := by
  rw [← Fintype.card_congr (anchorEquiv h j e)]
  simp only [Fintype.card_prod,Fintype.card_fin]
  ring

/-- Only actual own directions assigned to a cross sector and the
actual first-only prefix are retained. In particular ALL filler
columns and ALL anchor-internal own columns are omitted. -/
def CrossCol (l : ℕ) : Orig h t j e f p → Prop
  | .inl (s,.inl _) => t ≤ s.val
  | .inl (s,.inr (.inl k)) => t ≤ s.val ∨ h ≤ k.val
  | .inl (s,.inr (.inr k)) => t ≤ s.val ∨ h ≤ k.val
  | .inr (.inl _) => False
  | .inr (.inr (s,_)) => s.val < l

noncomputable instance (l : ℕ) : DecidablePred (CrossCol (h:=h) (t:=t) (j:=j) (e:=e) (f:=f) (p:=p) l) := by
  intro q
  rcases q with ⟨s,i|k|k⟩|k|⟨s,i⟩ <;> unfold CrossCol <;> infer_instance

noncomputable def crossProjection (d : Data h t j e f p) (l : ℕ) (eps : ℂ) :
    Matrix {q : Row h j e // ¬AnchorRow q}
      {u : Orig h t j e f p // CrossCol l u} ℂ :=
  (prefixMatrix d l eps).submatrix Subtype.val Subtype.val

theorem anchor_y_zero (d : Data h t j e f p) (hs : Respects d)
    (ht : h ≠ 6 → t ≤ h) (s : Fin (r t j)) (i : Fin (b h j))
    (hmark : s.val < t) (hi : h ≤ i.val) (eps : ℂ) :
    (Y d s i:ℂ)+eps*(dY d s i:ℂ)=0 := by
  have hbad : ¬markAllowed h t s.val i.val := by
    unfold markAllowed
    rw [if_pos hmark]
    split_ifs with H
    · omega
    · have h := ht H
      omega
  rw [hs.1 s i hbad,hs.2.2.1 s i (Or.inl hmark)]
  simp

theorem anchor_z_zero (d : Data h t j e f p) (hs : Respects d)
    (ht : h ≠ 6 → t ≤ h) (s : Fin (r t j)) (i : Fin (c h j e))
    (hmark : s.val < t) (hi : h ≤ i.val) (eps : ℂ) :
    (Z d s i:ℂ)+eps*(dZ d s i:ℂ)=0 := by
  have hbad : ¬markAllowed h t s.val i.val := by
    unfold markAllowed
    rw [if_pos hmark]
    split_ifs with H
    · omega
    · have h := ht H
      omega
  rw [hs.2.1 s i hbad,hs.2.2.2.1 s i (Or.inl hmark)]
  simp

/-- Omitted columns are actually zero on the off-anchor rows.
For an anchor own mark the perturbation is zero and its support
lies in the anchor. Filler columns have no off-anchor entries. -/
theorem omitted_zero (d : Data h t j e f p) (hs : Respects d)
    (ht : h ≠ 6 → t ≤ h) (l : ℕ) (eps : ℂ)
    (q : Row h j e) (hq : ¬AnchorRow q) (u : Orig h t j e f p)
    (hu : ¬CrossCol l u) : prefixMatrix d l eps q u=0 := by
  classical
  have houtside : h ≤ q.2.1.val ∨ h ≤ q.2.2.val := by
    unfold AnchorRow at hq
    omega
  rcases u with ⟨s,i|k|k⟩|k|⟨s,i⟩
  · have hmark : s.val < t := by simpa [CrossCol] using hu
    rw [own_column]
    rcases houtside with hy|hz
    · simp [GroupedCollisionGlue.tangent,anchor_y_zero d hs ht s q.2.1 hmark hy eps]
    · simp [GroupedCollisionGlue.tangent,anchor_z_zero d hs ht s q.2.2 hmark hz eps]
  · have hh : s.val < t ∧ k.val < h := by
      simp only [CrossCol,not_or,not_le] at hu
      exact hu
    rw [own_column]
    by_cases hk : k=q.2.1
    · have hz : h ≤ q.2.2.val := by
        have H := hh.2
        rw [hk] at H
        omega
      simp [GroupedCollisionGlue.tangent,hk,
        anchor_z_zero d hs ht s q.2.2 hh.1 hz eps]
    · simp [GroupedCollisionGlue.tangent,hk]
  · have hh : s.val < t ∧ k.val < h := by
      simp only [CrossCol,not_or,not_le] at hu
      exact hu
    rw [own_column]
    by_cases hk : k=q.2.2
    · have hy : h ≤ q.2.1.val := by
        have H := hh.2
        rw [hk] at H
        omega
      simp [GroupedCollisionGlue.tangent,hk,
        anchor_y_zero d hs ht s q.2.1 hh.1 hy eps]
    · simp [GroupedCollisionGlue.tangent,hk]
  · rw [filler_column]
    have H : ¬(q.2.1.val < h ∧ q.2.2.val < h ∧
        k.val=q.1.val*h*h+q.2.1.val*h+q.2.2.val) :=
      fun h => hq ⟨h.1,h.2.1⟩
    rw [if_neg H]
  · have hnot : ¬s.val < l := hu
    rw [radial_column]
    simp [hnot]

/-- Actual cross-sector rank extracted from the finite prefix
matrix. Deleting the anchor rows and artificial filler can cost
at most 3h²; all further omitted columns are already zero. -/
theorem cross_projection_rank (d : Data h t j e f p) (hs : Respects d)
    (ht : h ≠ 6 → t ≤ h) (l : ℕ) (eps : ℂ) :
    (prefixMatrix d l eps).rank-3*h*h ≤ (crossProjection d l eps).rank := by
  classical
  let N := (prefixMatrix d l eps).submatrix
    (fun q : {q : Row h j e // ¬AnchorRow q} => q.val) id
  have H := rank_delete_rows (prefixMatrix d l eps) (fun q => ¬AnchorRow q)
  let equiv : {q : Row h j e // ¬¬AnchorRow q} ≃
      {q : Row h j e // AnchorRow q} :=
    { toFun := fun q => ⟨q.val,by simpa only [not_not] using q.property⟩
      invFun := fun q => ⟨q.val,by simpa only [not_not] using q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr equiv,anchor_card] at H
  have he := rank_delete_zero_columns N (CrossCol l) (by
    intro c hc q
    exact omitted_zero d hs ht l eps q.val q.property c hc)
  change (crossProjection d l eps).rank=N.rank at he
  change (prefixMatrix d l eps).rank ≤ N.rank+3*h*h at H
  omega

open SatelliteJetLibrary in
/-- All four full three-satellite cross profiles yield the required
rank on precisely the actual cross rows/columns, with no fictitious
anchor filler directions. Every prefix uses the original witness. -/
theorem cross_library (hJet : JetCrossProvider) (a : Fin 4) (ha : a.val < 3) :
    let P := crossProfile a
    ∃ d : Data P.h P.t P.j P.e P.f P.p,
      Respects d ∧ ∃ eps : ℂ,eps ≠ 0 ∧ ∀ l ≤ P.p,
        prefixCount P.h P.j P.e l P.baseRank P.fillRank-3*P.h*P.h ≤ (crossProjection d l eps).rank := by
  dsimp only
  let P := crossProfile a
  obtain ⟨d,hs,eps,he,hprefix⟩ := hJet a ha
  have ht : P.h ≠ 6 → P.t ≤ P.h := by
    fin_cases a <;> decide
  refine ⟨d,hs,eps,he,?_⟩
  intro l hl
  have H := cross_projection_rank d hs ht l eps
  exact (Nat.sub_le_sub_right (hprefix l hl) _).trans H

#print axioms rank_delete_rows
#print axioms rank_delete_zero_columns
#print axioms cross_projection_rank
#print axioms cross_library

end ResearchVerification.Friedland.SquareH2.SatelliteTileProjection
