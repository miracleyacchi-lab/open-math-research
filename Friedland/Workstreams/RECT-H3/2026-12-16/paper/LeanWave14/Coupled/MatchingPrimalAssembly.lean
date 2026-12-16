import MatchingPrimalCharts

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial
noncomputable section
variable {a b c r t q n d : ℕ}

theorem lower_ext (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (u : Fin t) (j : Fin n) (i : Fin a) (s : ExteriorCol a b r t (n*t)) :
    ((primalMatrix E Q e m g).map (eval p)) (.inr (u,j,i)) (.inl s) = 0 := by
  change eval p 0=0
  exact map_zero _

theorem lower_don (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (u : Fin t) (j : Fin n) (i : Fin a) (v : Fin t) (s : AssemblyDonorCol q t) :
    ((primalMatrix E Q e m g).map (eval p)) (.inr (u,j,i)) (.inr (v,s)) =
    if u=v then eval p (assemblyDonorMatrix (multiDonorBlock E Q ((E.edge m).symm g)) u (e j,i) s)
      else 0 := by
  change eval p (if u=v then _ else 0) = _
  by_cases h : u=v <;> simp [h]

theorem upper_ext (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (i : Fin a × Fin b) (s : ExteriorCol a b r t (n*t)) :
    ((primalMatrix E Q e m g).map (eval p)) (.inl i) (.inl s) =
    eval p (exteriorMatrix (multiBlock (restrictLayout E e) Q g) i s) := rfl

theorem upper_don (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (i : Fin a × Fin b) (v : Fin t) (s : AssemblyDonorCol q t) :
    ((primalMatrix E Q e m g).map (eval p)) (.inl i) (.inr (v,s)) =
    eval p (assemblyDonorMatrix (multiDonorBlock E Q ((E.edge m).symm g)) v (m,i.1) s) *
      rightRaw p (Q ((E.edge m).symm g,v)) i.2 := by
  change eval p (_ * X _) = _
  rw [map_mul,eval_X]
  rfl

theorem slot_lower (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (v : PrimalCol a b r t q n → ℂ) (u : Fin t) (j : Fin n) (i : Fin a) :
    ((primalMatrix E Q e m g).map (eval p)).mulVec v (.inr (u,j,i)) =
      donorEval E Q p ((E.edge m).symm g) u (fun k => v (.inr (u,k))) (e j,i) := by
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [lower_ext,lower_don,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single u]
  · simp [donorEval,Matrix.mulVec_apply_eq_sum]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem upper_scalar (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (v : PrimalCol a b r t q n → ℂ) (i : Fin a × Fin b) :
    ((primalMatrix E Q e m g).map (eval p)).mulVec v (.inl i) =
      (∑ k, eval p (exteriorMatrix (multiBlock (restrictLayout E e) Q g) i k) * v (.inl k)) +
      (∑ u, donorEval E Q p ((E.edge m).symm g) u
        (fun k => v (.inr (u,k))) (m,i.1) * rightRaw p (Q ((E.edge m).symm g,u)) i.2) := by
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [upper_ext,upper_don]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [donorEval,Matrix.mulVec_apply_eq_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.map_apply]
  ring

theorem slot_upper (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (v : PrimalCol a b r t q n → ℂ) :
    placeSlice g (fun s => ((primalMatrix E Q e m g).map (eval p)).mulVec v (.inl s)) =
      (∑ k, v (.inl k) • placeSlice g
        (fun ij => eval p (exteriorMatrix (multiBlock (restrictLayout E e) Q g) ij k))) +
      (∑ u, box (fun i => donorEval E Q p ((E.edge m).symm g) u
        (fun k => v (.inr (u,k))) (m,i)) (rightRaw p (Q ((E.edge m).symm g,u))) (axis g)) := by
  funext w
  change (((primalMatrix E Q e m g).map (eval p)).mulVec v (.inl (w.1,w.2.1))) *
    axis g w.2.2 = _
  rw [upper_scalar,add_mul]
  simp only [placeSlice,box,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · simp only [mul_assoc]

/-- Polynomial receiver rank plus genuine offmatching rank are sufficient
for the common bounded integer grid. The sole unconstructed input here is
the local combined receiver witness, not any global rank or genericity. -/
theorem grid_of_primal_charts (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (e : Fin n ↪ Fin q) (m : Fin q)
    (he : ∀ j, e j ≠ m) (hs : ∀ j, j ≠ m → j ∈ Set.range e)
    (ht : n*d+1≤t) (ha : a=t+d+1)
    (hRecv : ∀ g, ∃ p : PairVar a b r → ℂ,
      Function.Surjective ((primalMatrix E Q e m g).map (eval p)).mulVec) :
    GridSpan a b c r := by
  let Row : Fin c ⊕ (Fin c × Fin t) → Type := Sum.elim
    (fun _ => PrimalRow a b n t) (fun _ => Fin n × Fin a)
  let Col : Fin c ⊕ (Fin c × Fin t) → Type := Sum.elim
    (fun _ => PrimalCol a b r t q n) (fun _ => AssemblyDonorCol q t)
  let M : ∀ i, Matrix (Row i) (Col i) (MvPolynomial (PairVar a b r) ℂ)
    | .inl g => primalMatrix E Q e m g
    | .inr (g,u) => offMatrix (multiDonorBlock E Q g) u e
  let _ : ∀ i, Fintype (Row i) := fun i => by cases i <;> dsimp [Row] <;> infer_instance
  let _ : ∀ i, Fintype (Col i) := fun i => by cases i <;> dsimp [Col] <;> infer_instance
  obtain ⟨p,hp⟩ := Contact.simultaneous_surjective M (by
    rintro (g|⟨g,u⟩)
    · exact hRecv g
    · exact off_chart (multiDonorBlock E Q g) u e ht ha)
  have hO (g : Fin c) (u : Fin t) :
      Function.Surjective ((offMatrix (multiDonorBlock E Q g) u e).map (eval p)).mulVec :=
    hp (.inr (g,u))
  let S := primalLimit E Q p m
  have hS (g : Fin c) (y : Fin a × Fin b → ℂ) : placeSlice g y ∈ S := by
    have hM : Function.Surjective ((primalMatrix E Q e m g).map (eval p)).mulVec :=
      hp (.inl g)
    obtain ⟨v,hv⟩ := hM (Sum.elim y 0)
    have hY : y = fun s => ((primalMatrix E Q e m g).map (eval p)).mulVec v (.inl s) := by
      funext s
      exact (congrFun hv (.inl s)).symm
    rw [hY,slot_upper]
    apply S.add_mem
    · exact S.sum_mem fun k _ => S.smul_mem _
        (primal_exterior_column E Q p e m g he hO hs k)
    · apply S.sum_mem
      intro u _
      have hz : ∀ k i, k ≠ m → donorEval E Q p ((E.edge m).symm g) u
          (fun l => v (.inr (u,l))) (k,i) = 0 := by
        intro k i hk
        obtain ⟨j,rfl⟩ := hs k hk
        rw [← slot_lower]
        exact congrFun hv (.inr (u,j,i))
      have H := primal_matched_kernel E Q p m ((E.edge m).symm g) u
        (fun k => v (.inr (u,k))) hz
      rwa [(E.edge m).apply_symm_apply g] at H
  apply grid_of_primal_limit E Q p m
  apply top_unique
  intro T _
  have H : T = ∑ g : Fin c, placeSlice g (fun ij => T (ij.1,ij.2,g)) := by
    funext w
    simp [placeSlice,axis,Finset.sum_apply,mul_ite]
  rw [H]
  exact S.sum_mem fun g _ => hS _ _

#print axioms grid_of_primal_charts
end
end RectangularH3.Boundary.Matching
