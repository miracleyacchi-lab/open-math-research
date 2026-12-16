import GF5FactoredSplit

/-! Exact nested quotient checker. Solves the donor quotient first,
the independent owners second, and radial coordinates last. This
constructs a right inverse on every actual tensor without ever forming
an ambient finite row elimination. -/
namespace RectangularH3.GF5
open Matrix

variable {a b c r d e : ℕ}

def sliceArms (D : Data a b c r d e) (u : Fin r → Fin (a+b) → F) (k : Fin c) :
    Fin (a*b) → F :=
  ∑ t, third D.Z D.tag t k • (arm D.X D.Y t).mulVec (u t)

theorem project_slice (D : Data a b c r d e) (V : Valid D)
    (u : Fin r → Fin (a+b) → F) (k : Fin c) :
    D.Q.mulVec (sliceArms D u k) =
      (D.G (D.tag (.inl k))).mulVec (u (D.tag (.inl k))) +
      ∑ t : Fin d, D.Z t k • (D.G (D.tag (.inr t))).mulVec (u (D.tag (.inr t))) := by
  unfold sliceArms
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,V.hG]
  rw [← D.tag.sum_comp,Fintype.sum_sum_type]
  simp only [third,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,ite_smul,one_smul,
    zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem factored_surjective (D : Data a b c r d e) (V : Valid D) :
    Function.Surjective (tangentMatrix D.X D.Y (third D.Z D.tag)).mulVec := by
  classical
  intro T
  let R (k : Fin c) (h : Fin (a*b)) := T ((finProdFinEquiv.symm h).1,(finProdFinEquiv.symm h).2,k)
  let Y (k : Fin c) := D.Q.mulVec (R k)
  let C (i : Fin (c*2)) :=
    let (k,j) := finProdFinEquiv.symm i
    (D.H k).mulVec (Y k) j
  let w := D.Bdonor.mulVec C
  let ud (t : Fin d) (l : Fin (a+b)) := w (finProdFinEquiv (t,l))
  let delta (k : Fin c) := ∑ t : Fin d, D.Z t k • (D.G (D.tag (.inr t))).mulVec (ud t)
  have hw : D.Donor.mulVec w=C := by
    rw [show w=D.Bdonor.mulVec C from rfl,Matrix.mulVec_mulVec,V.hD,Matrix.one_mulVec]
  have hd (k : Fin c) : (D.H k).mulVec (delta k) = (D.H k).mulVec (Y k) := by
    funext j
    have hdj := congrFun hw (finProdFinEquiv (k,j))
    rw [V.hDonor,donor_mulVec] at hdj
    simpa only [C,Equiv.symm_apply_apply,delta,ud] using hdj
  have hown (k : Fin c) : ∃ u : Fin (a+b) → F,
      (D.G (D.tag (.inl k))).mulVec u = Y k - delta k := by
    apply split_fill (D.G (D.tag (.inl k))) (D.H k) (D.Sown k) (D.Bown k)
      (V.hHG k) (V.hHS k) (V.hOwn k)
    rw [Matrix.mulVec_sub,hd,sub_self]
  choose uo huo using hown
  let u (t : Fin r) := (D.tag.symm t).elim uo ud
  have hp (k : Fin c) : D.Q.mulVec (sliceArms D u k) = Y k := by
    rw [project_slice D V u]
    simp only [u,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,huo]
    change Y k - delta k + delta k = Y k
    exact sub_add_cancel _ _
  have hrad (k : Fin c) : ∃ wr : Fin r → F,
      (radial D.X D.Y).mulVec wr = R k - sliceArms D u k := by
    apply split_fill (radial D.X D.Y) D.Q D.S D.B V.hQR V.hQS V.hRad
    rw [Matrix.mulVec_sub,hp]
    exact sub_self _
  choose wr hwr using hrad
  let q : ArmIndex a b c r → F := fun (t,s) =>
    match s with
    | .inl i => u t (finSumFinEquiv (.inl i))
    | .inr (.inl j) => u t (finSumFinEquiv (.inr j))
    | .inr (.inr k) => wr k t
  refine ⟨q,?_⟩
  funext ⟨i,j,k⟩
  have hk : sliceArms D u k + (radial D.X D.Y).mulVec (wr k) = R k := by
    rw [hwr]
    abel
  have he := congrFun hk (finProdFinEquiv (i,j))
  refine (tangentMatrix_action (R := F) (fun t i => D.X t i) (fun t j => D.Y t j)
    (fun t k => third D.Z D.tag t k) q i j k).trans ?_
  simp only [R,Equiv.symm_apply_apply] at he
  refine Eq.trans ?_ he
  change _ = ((∑ t, third D.Z D.tag t k • (arm D.X D.Y t).mulVec (u t)) +
    (radial D.X D.Y).mulVec (wr k)) (finProdFinEquiv (i,j))
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [arm_mulVec]
  simp only [Matrix.mulVec,dotProduct,radial,Matrix.of_apply,Equiv.symm_apply_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ => by simp only [q]; ring)

theorem grid_of_factored5 (D : Data a b c r d e) (V : Valid D)
    (hsize : 5 ≤ 2*(a*b*c)+1) : GridSpan a b c r := by
  have : NeZero (5 : ℕ) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact grid_of_mod_tangent_of_modulus_le (p := 5) hsize D.X D.Y (third D.Z D.tag) (factored_surjective D V)

#print axioms factored_surjective
#print axioms grid_of_factored5
end RectangularH3.GF5
