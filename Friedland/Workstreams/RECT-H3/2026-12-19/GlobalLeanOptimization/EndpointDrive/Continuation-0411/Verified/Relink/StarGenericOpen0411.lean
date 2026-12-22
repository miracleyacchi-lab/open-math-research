import StarPhysical0338
import CommonBlockOpen0338

namespace RectangularH3.StarBlocks0338
open Matrix MvPolynomial
open scoped BigOperators

abbrev Vars (b c r n : ℕ) :=
  S r n × (Fin 5 ⊕ ((Fin b ⊕ Fin 2) ⊕ (Fin c ⊕ Fin 2)))

noncomputable def genericMarks (b c r n : ℕ) : Marks b c r n (MvPolynomial (Vars b c r n) ℂ) where
  x0 t i := X (.inl t,.inl i)
  y0 t k := X (.inl t,.inr (.inl (.inl k)))
  z0 t k := X (.inl t,.inr (.inr (.inl k)))
  x1 j t i := X (.inr (j,t),.inl i)
  y1 j t k := X (.inr (j,t),.inr (.inl k))
  z1 j t k := X (.inr (j,t),.inr (.inr k))

def actualMarks {b c r n : ℕ} (v : Vars b c r n → ℂ) : Marks b c r n ℂ where
  x0 t i := v (.inl t,.inl i)
  y0 t k := v (.inl t,.inr (.inl (.inl k)))
  z0 t k := v (.inl t,.inr (.inr (.inl k)))
  x1 j t i := v (.inr (j,t),.inl i)
  y1 j t k := v (.inr (j,t),.inr (.inl k))
  z1 j t k := v (.inr (j,t),.inr (.inr k))

def chart {b c r n} (P : Marks b c r n ℂ) : Vars b c r n → ℂ
  | (.inl t,.inl i) => P.x0 t i
  | (.inl t,.inr (.inl (.inl k))) => P.y0 t k
  | (.inl _,.inr (.inl (.inr _))) => 0
  | (.inl t,.inr (.inr (.inl k))) => P.z0 t k
  | (.inl _,.inr (.inr (.inr _))) => 0
  | (.inr (j,t),.inl i) => P.x1 j t i
  | (.inr (j,t),.inr (.inl k)) => P.y1 j t k
  | (.inr (j,t),.inr (.inr k)) => P.z1 j t k

theorem actual_chart {b c r n} (P : Marks b c r n ℂ) : actualMarks (chart P)=P := by
  cases P
  rfl

theorem phys_eval {b c r n} (v : Vars b c r n → ℂ) :
    (phys (genericMarks b c r n)).map (eval v)=phys (actualMarks v) := by
  classical
  ext ⟨a,b'|⟨p,b'⟩,c'|⟨q,c'⟩⟩ ⟨t|⟨s,t⟩,k|k|k⟩ <;>
    simp [phys,gx,gy,gz,Matrix.map_apply,genericMarks,actualMarks]
  all_goals split_ifs <;> simp

theorem common_physical {b c r n} (h : ∀ j : Tag n, ∃ P : Marks b c r n ℂ,
    Function.Surjective ((phys P).submatrix (row j) (col j)).mulVec) :
    ∃ P : Marks b c r n ℂ, Function.Surjective (phys P).mulVec := by
  let A (j : Tag n) := (phys (genericMarks b c r n)).submatrix (row j) (col j)
  have hh (j : Tag n) : ∃ v : Vars b c r n → ℂ, Function.Surjective ((A j).map (eval v)).mulVec := by
    obtain ⟨P,hP⟩ := h j
    refine ⟨chart P,?_⟩
    have he : (A j).map (eval (chart P))=(phys P).submatrix (row j) (col j) := by
      change ((phys (genericMarks b c r n)).submatrix _ _).map _=_
      rw [←Matrix.submatrix_map,phys_eval,actual_chart]
    rwa [he]
  obtain ⟨v,hv⟩ := common_surjective_eval A hh
  refine ⟨actualMarks v,physical_surjective _ (fun j=>?_ )⟩
  have he : (A j).map (eval v)=(phys (actualMarks v)).submatrix (row j) (col j) := by
    change ((phys (genericMarks b c r n)).submatrix _ _).map _=_
    rw [←Matrix.submatrix_map,phys_eval]
  exact he ▸ hv j

#print axioms common_physical
end RectangularH3.StarBlocks0338
