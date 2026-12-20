import SixOneActualD1SourceOnlyRawMatrix
import SixOneRawOwnerThreeRestrictions
import SixOneLiteralCommonFirstOmission
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
open scoped BigOperators
noncomputable section

/-- The original omitted-label chart always has enough columns: exactly the
pivot width in the odd case and one more in the even case. -/
def actualD1PivotSelected {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (d : ActualD1Label k s) : ActualD1PivotRows k s d.1 ↪ ActualD1Neighbor k s d :=
  (actualD1PivotRowEquiv k s d.1).symm.toEmbedding.trans
    ⟨Fin.castLE (by
      have hd := d1ActualFullDimensions hk hs d.1
      unfold ActualD1PivotN
      split_ifs at hd <;> omega), Fin.castLE_injective _⟩

def actualD1PhysicalPivot {k s : ℕ} (hk : 9 ≤ k) (d : ActualD1Label k s)
    (x : Fin 6 × Fin (3*k+s) × Fin (3*k+s) → ℂ) :
    Matrix (ActualD1PivotRows k s d.1) (ActualD1Neighbor k s d) ℂ :=
  actualFullPivotFromFrames x d.1 (d.1+1) (d.1+2)
    (actualD1OwnerRow hk (d.1+1) ∘ actualD1FullRowIndex hk (d.1+1))
    (actualD1OwnerRow hk (d.1+2) ∘ actualD1FullRowIndex hk (d.1+2))
    (actualD1OwnerMarkPos hk d)
    (fun j => actualD1OwnerMarkPos hk (actualD1Neighbor k s d j))

def actualD1PivotNumerator {k s : ℕ} (hk : 9 ≤ k) (d : ActualD1Label k s) :
    Matrix (ActualD1PivotRows k s d.1) (ActualD1Neighbor k s d)
      (MvPolynomial (Fin 6 × Fin (3*k+s) × Fin (3*k+s)) ℂ) :=
  rawFullPivotNumerator d.1 (d.1+1) (d.1+2)
    (actualD1OwnerRow hk (d.1+1) ∘ actualD1FullRowIndex hk (d.1+1))
    (actualD1OwnerRow hk (d.1+2) ∘ actualD1FullRowIndex hk (d.1+2))
    (actualD1OwnerMarkPos hk d)
    (fun j => actualD1OwnerMarkPos hk (actualD1Neighbor k s d j))

def actualD1PivotMinor {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (d : ActualD1Label k s) :
    MvPolynomial (Fin 6 × Fin (3*k+s) × Fin (3*k+s)) ℂ :=
  ((actualD1PivotNumerator hk d).submatrix id (actualD1PivotSelected hk hs d)).det

/-- Construct the exact literal full pivot minor at one specialization of
the original owner frames. The same selected column formula works for both
parities; there is no extra local rank hypothesis. -/
theorem actualD1PivotMinor_ne_zero {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (d : ActualD1Label k s) : actualD1PivotMinor hk hs d ≠ 0 := by
  classical
  let u := d.1
  let J := Fin (d1ActualM k s u)
  let R := ActualD1PivotRows k s u
  let N := ActualD1Neighbor k s d
  let E := actualD1OmitEquiv k s d
  let sel := actualD1PivotSelected hk hs d
  let j₀ := E none
  let chooseCol (r : R) : J := E (some (sel r))
  have hi : Injective chooseCol := fun _ _ h => sel.injective (Option.some.inj (E.injective h))
  have hno (r : R) : j₀ ≠ chooseCol r := by
    intro h
    have he := E.injective h
    cases he
  let H : Matrix R J ℂ := Matrix.of fun r j => if j=chooseCol r then 1 else 0
  have hget (z : J → ℂ) (r : R) : H.mulVec z r = z (chooseCol r) := by
    simp only [H,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single (chooseCol r)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hs₀ (q : R → ℂ) : ∃ z : J → ℂ, (∑ j,z j)=0 ∧ H.mulVec z=q := by
    let y := Function.extend chooseCol q 0
    let z := y + Pi.single j₀ (-∑ j,y j)
    refine ⟨z,by simp [z,Finset.sum_add_distrib],?_⟩
    funext r
    rw [hget]
    have hy : y (chooseCol r)=q r := hi.extend_apply q 0 r
    simp only [z,Pi.add_apply,Pi.single_apply,Ne.symm (hno r),if_false,add_zero,hy]
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨hU,hV⟩ := literal_common_first_projector_surj H hs₀
  let lay (v : Fin 6) :=
    (Equiv.sumCongr (actualD1FullRowIndex hk v) (Equiv.refl (Fin (d1ActualM k s v)))).trans
      (actualD1OwnerIndex hk v)
  let col : J ↪ Fin (3*k+s) :=
    (Function.Embedding.inr : J ↪ Fin (d1ActualK k s u) ⊕ J).trans
      (actualD1OwnerIndex hk u).toEmbedding
  obtain ⟨F₁,hd₁,hF₁⟩ := rawOwner_realize_restriction (lay (u+1)) col
    (Matrix.of fun a j => commonFirstU H j a) hU
  obtain ⟨F₂,hd₂,hF₂⟩ := rawOwner_realize_restriction (lay (u+2)) col
    (Matrix.of fun a j => commonFirstV H j a) hV
  have hd : u≠u+1 ∧ u≠u+2 ∧ u+1≠u+2 := (by decide : ∀ v : Fin 6, v≠v+1 ∧ v≠v+2 ∧ v+1≠v+2) u
  let F (v : Fin 6) := if v=u+1 then F₁ else if v=u+2 then F₂ else 1
  let x (p : Fin 6 × Fin (3*k+s) × Fin (3*k+s)) := F p.1 p.2.1 p.2.2
  have hx (v : Fin 6) : (rawOwnerFrame v).map (eval x) = F v := by
    ext i j
    simp [rawOwnerFrame,x]
  have hf₁ : F (u+1) = F₁ := by simp [F]
  have hf₂ : F (u+2) = F₂ := by simp [F,Ne.symm hd.2.2]
  have hfu : F u = 1 := by simp [F,hd.1,hd.2.1]
  have he₁ : eval x (rawOwnerFrame (B:=Fin (3*k+s)) (u+1)).det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hx,hf₁]
    exact hd₁
  have he₂ : eval x (rawOwnerFrame (B:=Fin (3*k+s)) (u+2)).det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hx,hf₂]
    exact hd₂
  have hU' (q : Fin ((d1ActualK k s (u+1)-1)+1)) (j : J) :
      ((((rawOwnerFrame (u+1)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
        ((actualD1OwnerRow hk (u+1) ∘ actualD1FullRowIndex hk (u+1)) q) (col j) =
      commonFirstU H j q := by
    rw [hx,hx,hf₁,hfu,mul_one]
    exact hF₁ q j
  have hV' (q : Fin ((d1ActualK k s (u+2)-1)+1)) (j : J) :
      ((((rawOwnerFrame (u+2)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
        ((actualD1OwnerRow hk (u+2) ∘ actualD1FullRowIndex hk (u+2)) q) (col j) =
      commonFirstV H j q := by
    rw [hx,hx,hf₂,hfu,mul_one]
    exact hF₂ q j
  have hz (r : R) : H r j₀ = 0 := if_neg (hno r)
  have hj (r j : R) : H r (chooseCol j) = if r=j then 1 else 0 := by
    change (if chooseCol j=chooseCol r then 1 else 0) = _
    by_cases h : r=j
    · subst j
      simp
    · have h' : chooseCol j ≠ chooseCol r := fun h' => h (hi h').symm
      simp [h,h']
  have hD : ((actualD1PhysicalPivot hk d x).submatrix id sel) = (1 : Matrix R R ℂ) := by
    ext r j
    have hl : col j₀ = actualD1OwnerMarkPos hk d := by
      change actualD1OwnerIndex hk d.1 (Sum.inr (E none)) = _
      rw [actualD1OmitEquiv_none] <;> rfl
    have hP : actualD1PhysicalPivot hk d x =
        actualFullPivotFromFrames x u (u+1) (u+2)
          (actualD1OwnerRow hk (u+1) ∘ actualD1FullRowIndex hk (u+1))
          (actualD1OwnerRow hk (u+2) ∘ actualD1FullRowIndex hk (u+2))
          (col j₀) (fun j : N => col (E (some j))) := by
      rw [hl]
      rfl
    rw [hP]
    cases r with
    | inl r =>
      change linePivot
        (fun q => ((((rawOwnerFrame (u+1)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
          Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
          ((actualD1OwnerRow hk (u+1) ∘ actualD1FullRowIndex hk (u+1)) q) (col j₀))
        (fun q => ((((rawOwnerFrame (u+1)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
          Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
          ((actualD1OwnerRow hk (u+1) ∘ actualD1FullRowIndex hk (u+1)) q) (col (chooseCol j))) r = _
      simp only [hU',linePivot,commonFirstU,Fin.cases_zero,Fin.cases_succ,one_mul,mul_one,hz,sub_zero,hj,Matrix.one_apply]
    | inr r =>
      change linePivot
        (fun q => ((((rawOwnerFrame (u+2)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
          Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
          ((actualD1OwnerRow hk (u+2) ∘ actualD1FullRowIndex hk (u+2)) q) (col j₀))
        (fun q => ((((rawOwnerFrame (u+2)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
          Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
          ((actualD1OwnerRow hk (u+2) ∘ actualD1FullRowIndex hk (u+2)) q) (col (chooseCol j))) r = _
      simp only [hV',linePivot,commonFirstV,Fin.cases_zero,Fin.cases_succ,one_mul,mul_one,hz,sub_zero,hj,Matrix.one_apply]
  have hminor : ((actualD1PhysicalPivot hk d x).submatrix id sel).det ≠ 0 := by rw [hD,Matrix.det_one]; exact one_ne_zero
  apply rawFullPivot_minor_ne x _ _ _ _ _ _ _ _ he₁ he₂
  exact hminor
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1PivotMinor_ne_zero
