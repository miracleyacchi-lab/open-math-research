import ActualOutsideSymmetry134
import ActualOutsideOpen133

/-! Full spark on the outside set: prove projection-rank constancy on a
common open for the genuine relation matrix, then use every permutation
of unselected labels, fixing each selected label. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k N ρ : ℕ}

theorem outside_projection_equal_open134 (w : Word133 r a b c) (hw : WordEquivariant133 w)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (hcover : Set.range out = (Set.range s)ᶜ) :
    Contact.Generic (fun z : Marks r a b c → ℂ => ∀ t u : Fin ρ ↪ Fin N,
      finrank ℂ ((outsideRelationSpace133 w z s out).map (restrict28 t)) =
      finrank ℂ ((outsideRelationSpace133 w z s out).map (restrict28 u))) := by
  classical
  obtain ⟨P,hP,hconst⟩ := generic_projection_constant28 (actualRelationMatrix134 w s out)
    (outsideEmbed134 (k := k)) ρ
  have hsym := Contact.generic_forall (fun g => generic_mark_reindex134 hP g)
  apply (hP.and hsym).mono
  rintro z ⟨hz,hperm⟩ t u
  obtain ⟨g,hgu⟩ := Equiv.Perm.exists_extending_pair t u t.injective u.injective
  obtain ⟨G,hGs,hGo⟩ := extend_outside_perm134 s out hcover g
  let zm := z ∘ markAction a b c G
  have H := hconst z zm hz (hperm G) t
  rw [← outside_relation_polynomial134 w z s out,← outside_relation_polynomial134 w zm s out] at H
  rw [outside_restriction_transport134 w hw z s out G g hGs hGo t u hgu] at H
  exact H

abbrev FullSpark134 (C : Matrix (Fin N) (Fin ρ) ℂ) :=
  ∀ t : Fin ρ ↪ Fin N, (C.submatrix t id).det ≠ 0

def ActualRelationFrame134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) : Prop :=
  ∃ C : Matrix (Fin N) (Fin ρ) ℂ, FullSpark134 C ∧
    ∃ A : Matrix (Fin k) (Fin ρ) ℂ, ∀ e,
      (∑ i, C i e • outsideRadial133 z out i) -
       (∑ l, A l e • selectedLift133 w z s l) ∈ OutsideSelectedRadials133 z s

theorem actual_outside_spark_open134 (w : Word133 r a b c) (hw : WordEquivariant133 w)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (hcover : Set.range out = (Set.range s)ᶜ) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      ρ ≤ finrank ℂ (outsideRelationSpace133 w z s out) →
        ActualRelationFrame134 (ρ := ρ) w z s out) := by
  classical
  apply (outside_projection_equal_open134 (ρ := ρ) w hw s out hcover).mono
  intro z hRanks hr
  obtain ⟨C,hcol,hSpark⟩ := relation_spark28 (outsideRelationSpace133 w z s out) hr hRanks
  choose y hy using fun e => outside_relation_equation133 w z s out (C.col e) (hcol e)
  let A : Matrix (Fin k) (Fin ρ) ℂ := Matrix.of fun l e => y e l
  exact ⟨C,hSpark,A,hy⟩

theorem strict_actual_outside_frame134 (h : Strict a b c) (hc : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c)
    (s : Fin k ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (hcover : Set.range out = (Set.range s)ᶜ) (hb : 2*(k-1) < b) :
    ∃ (w : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c),
      WordEquivariant133 w ∧ WordInKernel133 w ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => eval z ∘ T ≠ 0 ∧ ContactWordPoint133 w z ∧
        (finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) + ρ ≤ k →
          ActualRelationFrame134 (ρ := ρ) w z s out)) := by
  obtain ⟨w,T,hw,hk,hTe,hTk,ho⟩ :=
    strict_actual_outside_open133 (ρ := ρ) h hc hfail hex s out hcover hb
  refine ⟨w,T,hw,hk,hTe,hTk, (ho.and (actual_outside_spark_open134 (ρ := ρ) w hw s out hcover)).mono ?_⟩
  rintro z ⟨⟨hne,hp,hr⟩,hSpark⟩
  exact ⟨hne,hp,fun hsize => hSpark (hr hsize).1⟩

#print axioms outside_projection_equal_open134
#print axioms strict_actual_outside_frame134
end
end RectangularH3.FortyEight.Mixed
