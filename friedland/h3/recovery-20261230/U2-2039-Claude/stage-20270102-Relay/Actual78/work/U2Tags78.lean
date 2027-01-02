import U2Family78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2300000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Global78
variable {m k l:ℕ} {I:Type} 

abbrev Place (T:Table) (a z:ℕ) :=
  Σ i:Fin a, Fin (site T z i.val).K × Fin (site T z i.val).l
abbrev Out (T:Table) (a z:ℕ) := Place T a z → ℂ
abbrev Piece (T:Table) (z:ℕ) (i:Fin a) :=
  Fin (site T z i.val).K → Fin (site T z i.val).l → ℂ

def includeAt (T:Table) (z:ℕ) (i:Fin a) : Piece T z i →ₗ[ℂ] Out T a z where
  toFun F d:=(LinearMap.single ℂ (Piece T z) i F d.1) d.2.1 d.2.2
  map_add' F G:=by ext d; simp [map_add]
  map_smul' r F:=by ext d; simp [map_smul]

def slice (v:C l) : C k →ₗ[ℂ] Repeat.V k l where
  toFun w:=tensor w v
  map_add' x y := by ext j p; simp [tensor,add_mul]
  map_smul' r x := by ext j p; simp [tensor,mul_assoc]

theorem all_tags (S:Submodule ℂ (Out T a z))
    (full:∀ i:Fin a,∀ F:Piece T z i, includeAt T z i F ∈ S) : S=⊤ := by
  apply eq_top_iff.mpr
  intro v _
  let f (i:Fin a) : Piece T z i:=fun p q=>v ⟨i,p,q⟩
  have e:v=∑ i,includeAt T z i (f i) := by
    funext d
    rw [Finset.sum_apply]
    have h:=congrArg (fun F:∀ i:Fin a,Piece T z i=>F d.1 d.2.1 d.2.2) (Finset.univ_sum_single f)
    simp only [Finset.sum_apply] at h
    exact h.symm
  rw [e]
  exact S.sum_mem fun i _=>full i (f i)

theorem inside {J L:Type} {F:J → Piece T z i} {G:L → Piece T z i}
    (S:Submodule ℂ (Out T a z))
    (full:span ℂ (Set.range F) ⊔ span ℂ (Set.range G)=⊤)
    (one:∀ j,includeAt T z i (F j)∈S) (two:∀ l,includeAt T z i (G l)∈S) :
    ∀ v,includeAt T z i v∈S := by
  have t:⊤≤ S.comap (includeAt T z i) := by
    rw [←full]
    exact sup_le (Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact one j))
      (Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact two j))
  exact fun _=>t Submodule.mem_top

#print axioms all_tags
#print axioms inside
end Global78
end
end RectangularH3.U2Jan.High77
