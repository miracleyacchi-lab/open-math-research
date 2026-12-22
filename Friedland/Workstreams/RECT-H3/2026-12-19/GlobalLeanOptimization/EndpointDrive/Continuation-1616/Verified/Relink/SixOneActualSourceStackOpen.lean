import SixOneActualOtherDonorFree
import SixOneActualOwnerIndex
import SixOneSourceSharedThird
import SixOneRawOwnerPairNumerator
import SixOneSourceSharedSubst
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
open scoped BigOperators
noncomputable section

def actualD1StackCols {k s : ℕ} (hk : 9 ≤ k) (u g : Fin 6) :
    (Fin (d1ActualK k s u) ⊕ Fin (d1ActualK k s g)) ↪ Fin (3*k+s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have h := d1ActualExterior_capacity (s:=s) hk u g
    unfold d1ActualM at h
    have hu : d1ActualK k s u ≤ 3*k+s := by
      unfold d1ActualK d1EvenK
      split_ifs <;> omega
    omega))

def actualD1StackNumerator {k s : ℕ} (hk : 9 ≤ k) (u g : Fin 6) :
    MvPolynomial (Fin 6 × Fin (3*k+s) × Fin (3*k+s)) ℂ :=
  ((rawOwnerPairNumerator u g (actualD1OwnerRow hk u) (actualD1OwnerRow hk g)).submatrix
    id (actualD1StackCols hk u g)).det

theorem actualD1StackNumerator_ne_zero {k s : ℕ} (hk : 9 ≤ k) {u g : Fin 6} (hne : u≠g) :
    actualD1StackNumerator (s:=s) hk u g ≠ 0 :=
  rawOwnerPairNumerator_minor_ne u g hne (actualD1OwnerIndex hk u) (actualD1OwnerIndex hk g)
    (actualD1StackCols hk u g)

theorem actualD1_source_minor_on_stack_open {k s U : ℕ} (hk : 9 ≤ k) (g donor : Fin 6)
    (D : MvPolynomial
      (SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s) (Fin (2*(3*k+s)+U-1))) ℂ)
    (hD : D ≠ 0) :
    ∃ p : SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s) (Fin (2*(3*k+s)+U-1)) → ℂ,
      eval p D ≠ 0 ∧
      (∀ v, eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0) ∧
      ∀ d : ActualD1OtherDonor g donor,
        Surjective ((rawOwnerProjection (p ∘ Sum.inl) g (actualD1OwnerRow hk g)).domRestrict
          (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) d.val (actualD1OwnerRow hk d.val)))) := by
  classical
  let S := SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s) (Fin (2*(3*k+s)+U-1))
  let A (v : Fin 6) : MvPolynomial S ℂ := rename Sum.inl (rawOwnerFrame (B:=Fin (3*k+s)) v).det
  let B (d : ActualD1OtherDonor g donor) : MvPolynomial S ℂ :=
    rename Sum.inl (actualD1StackNumerator (s:=s) hk d.val g)
  have hA (v : Fin 6) : A v ≠ 0 := by
    intro he
    exact rawOwnerFrame_det_ne (B:=Fin (3*k+s)) v (rename_injective _ Sum.inl_injective (he.trans (map_zero _).symm))
  have hB (d : ActualD1OtherDonor g donor) : B d ≠ 0 := by
    intro he
    exact actualD1StackNumerator_ne_zero (s:=s) hk d.property.2.1
      (rename_injective _ Sum.inl_injective (he.trans (map_zero _).symm))
  have hprod : D * (∏ v,A v) * ∏ d,B d ≠ 0 :=
    mul_ne_zero (mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun v _ => hA v))
      (Finset.prod_ne_zero_iff.mpr fun d _ => hB d)
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hex : ∃ p, eval p (D * (∏ v,A v) * ∏ d,B d) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun p => by rw [h,map_zero])
  obtain ⟨p,hp⟩ := hex
  rw [map_mul,map_mul,map_prod,map_prod] at hp
  obtain ⟨hDA,hpB⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hpD,hpA⟩ := mul_ne_zero_iff.mp hDA
  have hv (v : Fin 6) : eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0 := by
    have hh := Finset.prod_ne_zero_iff.mp hpA v (Finset.mem_univ v)
    simpa only [A,eval_rename] using hh
  refine ⟨p,hpD,hv,fun d => ?_⟩
  have hh := Finset.prod_ne_zero_iff.mp hpB d (Finset.mem_univ d)
  have hh' : eval (p ∘ Sum.inl) (actualD1StackNumerator (s:=s) hk d.val g) ≠ 0 := by
    simpa only [B,eval_rename] using hh
  exact rawOwnerPairNumerator_restrict_onto (p ∘ Sum.inl) d.val g
    (actualD1OwnerRow hk d.val) (actualD1OwnerRow hk g) (actualD1StackCols hk d.val g)
    (hv d.val) (hv g) hh'

theorem actualD1_source_minor_on_literal_frame_open {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool)
    (D : MvPolynomial
      (SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s) (Fin (2*(3*k+s)+U-1))) ℂ)
    (hD : D ≠ 0) :
    let g := d1ActualPacketTarget (i,side)
    let donor := actualD1EvenOwner i
    let F := sourceSharedThirdFrame (B:=Fin (3*k+s)) g (actualD1ThirdFrameIndex hk hs hU g)
      (actualD1RemovedEmbed k s g)
    ∃ p : SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s) (Fin (2*(3*k+s)+U-1)) → ℂ,
      eval p D ≠ 0 ∧ eval p F.det ≠ 0 ∧
      (∀ v, eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0) ∧
      ∀ d : ActualD1OtherDonor g donor,
        Surjective ((rawOwnerProjection (p ∘ Sum.inl) g (actualD1OwnerRow hk g)).domRestrict
          (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) d.val (actualD1OwnerRow hk d.val)))) := by
  classical
  dsimp only
  let g := d1ActualPacketTarget (i,side)
  let E := actualD1ThirdFrameIndex hk hs hU g
  let R := actualD1RemovedEmbed k s g
  let F := sourceSharedThirdFrame (B:=Fin (3*k+s)) g E R
  have hF : F.det ≠ 0 := by
    obtain ⟨p,_,hp,_⟩ := sourceSharedThird_identity_witness (B:=Fin (3*k+s)) g E R 0 0
    intro h
    have he := congrArg (MvPolynomial.eval p) h
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hp,Matrix.det_one,map_zero] at he
    exact one_ne_zero he
  obtain ⟨p,hp,hO,hS⟩ := actualD1_source_minor_on_stack_open hk g (actualD1EvenOwner i)
    (D*F.det) (mul_ne_zero hD hF)
  rw [map_mul] at hp
  exact ⟨p,(mul_ne_zero_iff.mp hp).1,(mul_ne_zero_iff.mp hp).2,hO,hS⟩
end
end RectangularH3.FirstAxes.SixOne
