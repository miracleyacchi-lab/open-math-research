import CoreFanPrefixTransfer261
import CoreFanReindex262
import CoreFanWitnessFromMatrix200

/-! The graph-to-record handoff keeps the exact original quotient and
the original marked products from one graph witness. This allows the
scalar reserve theorem to extend that same witness. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {n q R : S → ℕ} {p B E h k : ℕ}

def fanGraphAgrees263 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (incl : Fin h ↪ Fin p)
    (wide : Fin B ≃ Col149 n) (marks : Fin (p*B-E) ≃ Label149 R)
    (W : CoreFanBaseWitness199 (B:=B) (E:=E) (Out149 q) incl)
    (z : LinearMap.range (graphProject154 (n:=n) (markedProject156 D L k))) : Prop :=
  ∃ (M : Matrix (Out149 q) (PairIndex156 n p) ℂ)
    (x : Label149 R → Fin p → ℂ) (y : Label149 R → Col149 n → ℂ),
    M * fanSource262 x y = 0 ∧
    Function.Surjective M.mulVec ∧ Function.Surjective (fanSource262 x y)ᵀ.mulVec ∧
    (∀ i : Fin p, i.val<k → (L i * markedMatrix156 M i).det ≠ 0) ∧
    z.val = actualGraph156 D L k M ∧
    (∀ i d j, W.M i d j = M d (i,wide j)) ∧
    W.oldX = x ∘ marks ∧ (∀ t j, W.oldY t j = y (marks t) (wide j))

theorem fan_get_graph_base263 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (incl : Fin h ↪ Fin p) (hsmall : ∀ i : Fin h, (incl i).val < k)
    (wide : Fin B ≃ Col149 n) (marks : Fin (p*B-E) ≃ Label149 R)
    (hSpan : Function.Surjective (fanGlobalPrefix255 D incl).mulVec)
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (J : LinearMap.range (graphProject154 (n:=n) (markedProject156 D L k)) ≃ₗ[ℂ] (Y → ℂ)) :
    ∃ P : MvPolynomial Y ℂ, P ≠ 0 ∧
      ∀ z ∈ coreGraphImage156 D L k, eval (J z) P ≠ 0 →
        ∃ W, fanGraphAgrees263 D L incl wide marks W z := by
  obtain ⟨P,hP,hGet⟩ := fan_actual_graph_span261 D L incl hsmall hSpan J
  refine ⟨P,hP,?_⟩
  intro z hz hzp
  obtain ⟨M,x,y,ha,hM,hRad,hPivot,he⟩ := hz
  have hs : Function.Surjective (fanPrefixMatrix262 M incl).mulVec :=
    hGet z hzp M (fun i => hPivot (incl i) (hsmall i)) he
  let N := M.submatrix id (Equiv.prodCongr (Equiv.refl (Fin p)) wide)
  let X := x ∘ marks
  let Y₀ := fun t j => y (marks t) (wide j)
  obtain ⟨hA,hR,hS⟩ := fan_reindex_certificate262 M x y wide marks incl ha hRad hs
  let W := coreFanBaseWitness_of_matrix200 incl N X Y₀ hA hR hS
  exact ⟨W,M,x,y,ha,hM,hRad,hPivot,he,fun _ _ _ => rfl,rfl,fun _ _ => rfl⟩

theorem fan_reserve_graph263 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (incl : Fin h ↪ Fin p) (hsmall : ∀ i : Fin h, (incl i).val < k)
    (wide : Fin B ≃ Col149 n) (marks : Fin (p*B-E) ≃ Label149 R)
    (hSpan : Function.Surjective (fanGlobalPrefix255 D incl).mulVec)
    {Y : Type} [Fintype Y] [DecidableEq Y]
    (J : LinearMap.range (graphProject154 (n:=n) (markedProject156 D L k)) ≃ₗ[ℂ] (Y → ℂ))
    (hDense : ∀ P : MvPolynomial Y ℂ, P ≠ 0 →
      ∃ z ∈ coreGraphImage156 D L k, eval (J z) P ≠ 0)
    {s T : ℕ} (mark : Fin k ↪ Fin p)
    (hT : k≤T) (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (hQ : Fintype.card (Out149 q)=E) (hE : E≤p*B)
    (P : MvPolynomial (ScalarGuardIndex199 mark s (Out149 q) ⊕ Y) ℂ)
    (hp : P ≠ 0) :
    ∃ x y, J.symm y ∈ coreGraphImage156 D L k ∧
      coreFanRealizes199 mark (fun W y => fanGraphAgrees263 D L incl wide marks W (J.symm y)) x y ∧
      eval (Sum.elim x y) P ≠ 0 := by
  obtain ⟨G,hG,hGet⟩ := fan_get_graph_base263 D L incl hsmall wide marks hSpan J
  let base (y : Y → ℂ) := J.symm y ∈ coreGraphImage156 D L k
  have hd (p : MvPolynomial Y ℂ) (h : p ≠ 0) :
      ∃ y, base y ∧ eval y p ≠ 0 := by
    obtain ⟨z,hz,hpz⟩ := hDense p h
    exact ⟨J z,by simpa only [base,LinearEquiv.symm_apply_apply] using hz,hpz⟩
  have hg (y : Y → ℂ) (h : base y) (hy : eval y G ≠ 0) :
      ∃ W, fanGraphAgrees263 D L incl wide marks W (J.symm y) :=
    hGet (J.symm y) h (by rwa [J.apply_symm_apply])
  obtain ⟨x,y,hy,_,hR,hP⟩ := coreFan_same_base199 mark hT cap extra hQ hE base G hG
    (fun W y => fanGraphAgrees263 D L incl wide marks W (J.symm y)) hd hg P hp
  exact ⟨x,y,hy,hR,hP⟩

#print axioms fan_reserve_graph263
end
end RectangularH3.FortyEight.SmallWide
