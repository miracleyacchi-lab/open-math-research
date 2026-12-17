import PaperTwoMarkOpen74
namespace RectangularH3.Paper
section
variable {K : Type*} [Field K]
variable {a b : ℕ}
def pairProduct74 (x : Fin a → K) (y : Fin b → K) : PairCell74 a b → K :=
  fun q => x q.1 * y q.2

def axisUnit74 {n : ℕ} (i : Fin n) : Fin n → K := Pi.single i 1

def labelPad74 {n : ℕ} (h : 2 ≤ n) (i : Fin 2) : Fin n := Fin.castLE h i

theorem coordinate_as_pair74 (q : PairCell74 a b) :
    (Pi.single q (1:K) : PairCell74 a b → K) =
      pairProduct74 (axisUnit74 q.1) (axisUnit74 q.2) := by
  funext p
  exact coordinate_product74 q p

theorem twoMark_no_conormal74 (ha : 2≤a) (hb : 2≤b) (r : TailVar74 a b → K)
    (hDet : MvPolynomial.eval r (twoMarkRows74 (K:=K)).det ≠ 0)
    (F : (PairCell74 a b → K) →ₗ[K] K)
    (hx : ∀ (i : Fin 2) (y : Fin b → K),
      F (pairProduct74 (axisUnit74 (labelPad74 ha i)) y) = 0)
    (hy : ∀ (i : Fin 2) (x : Fin a → K),
      F (pairProduct74 x (axisUnit74 (labelPad74 hb i))) = 0)
    (hTail : ∀ g : Fin (a-2) × Fin (b-2),
      F (pairProduct74 (fun x => r (g,Sum.inl x)) (fun y => r (g,Sum.inr y))) = 0) :
    F = 0 := by
  let M := (twoMarkRows74 (K:=K)).map (MvPolynomial.eval r)
  have hs : Submodule.span K (Set.range M.row) = ⊤ := twoMark_span_of_det74 r hDet
  have hn (p : PairCell74 a b) : F (M.row p)=0 := by
    by_cases h : p.1.val<2 ∨ p.2.val<2
    · have he : M.row p = (Pi.single p (1:K) : PairCell74 a b → K) := by
        funext q
        change MvPolynomial.eval r (twoMarkRows74 p q) = (Pi.single p (1:K) : PairCell74 a b → K) q
        simp only [twoMarkRows74, Matrix.of_apply,dif_pos h]
        by_cases hq : p=q
        · subst q
          simp
        · simp [hq, Ne.symm hq]
      rw [he,coordinate_as_pair74]
      rcases h with h|h
      · exact hx ⟨p.1.val,h⟩ (axisUnit74 p.2)
      · exact hy ⟨p.2.val,h⟩ (axisUnit74 p.1)
    · have he : M.row p =
          pairProduct74 (fun x => r (unpad74 p h,Sum.inl x))
            (fun y => r (unpad74 p h,Sum.inr y)) := by
        funext q
        change MvPolynomial.eval r (twoMarkRows74 p q) = _
        simp only [twoMarkRows74,Matrix.of_apply,dif_neg h,map_mul,MvPolynomial.eval_X,pairProduct74]
      rw [he]
      exact hTail (unpad74 p h)
  have hker : Submodule.span K (Set.range M.row) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact hn p
  apply LinearMap.ext
  intro x
  exact hker (hs.symm ▸ (show x ∈ (⊤ : Submodule K (PairCell74 a b → K)) from Submodule.mem_top))
end
#print axioms twoMark_no_conormal74
end RectangularH3.Paper
