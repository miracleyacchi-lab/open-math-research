import PacketQuotient
import FAV24CofactorPhysical2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

/-- One actual source coefficient vector. The main and earlier-terminal
rows use ordinary singletons (up to a nonzero column factor).
Terminal combination rows retain the true W_i restriction on main marks. -/
inductive SlotRecipe2039 (m k d : ℕ)
| single (j : Fin m)
| kernel (e : Fin k ⊕ Fin d ≃ Fin m) (j : Fin d) (mask : Fin m → Bool)

def SlotRecipe2039.pivot {m k d : ℕ} : SlotRecipe2039 m k d → Fin m
| .single j => j
| .kernel e j _ => e (.inr j)

def normalizedKernel2039 {m k d : ℕ} (Z : Matrix (Fin m) (Fin k) ℂ)
    (e : Fin k ⊕ Fin d ≃ Fin m) (j : Fin d) : Fin m → ℂ := by
  classical
  exact if h : Packet.Spark Z then Classical.choose
    (Packet.kernel_assignment Z h e (fun t=>if t=j then 1 else 0)).exists
    else 0

lemma normalizedKernel2039_valid {m k d : ℕ}
    (Z : Matrix (Fin m) (Fin k) ℂ) (h : Packet.Spark Z)
    (e : Fin k ⊕ Fin d ≃ Fin m) (j : Fin d) :
    Matrix.vecMul (normalizedKernel2039 Z e j) Z=0 ∧
      ∀t,normalizedKernel2039 Z e j (e (.inr t))=if t=j then 1 else 0 := by
  unfold normalizedKernel2039
  rw [dif_pos h]
  have hh := Classical.choose_spec
    (Packet.kernel_assignment Z h e (fun t=>if t=j then (1:ℂ) else 0)).exists
  refine ⟨hh.1,?_⟩
  intro t
  exact congrFun hh.2 t

def SlotRecipe2039.row {m k d : ℕ} (Z : Matrix (Fin m) (Fin k) ℂ) :
    SlotRecipe2039 m k d → Fin m → ℂ
| .single j => fun t=>if t=j then 1 else 0
| .kernel e j mask => fun t=>if mask t then normalizedKernel2039 Z e j t else 0

/-- Every other pivot that is used in a terminal row's coefficient
support must lie among the chosen d coordinates of that same kernel. -/
def SlotRecipe2039.compatible {m k d : ℕ}
    (x : SlotRecipe2039 m k d) (t : Fin m) : Prop :=
  match x with
  | .single _ => True
  | .kernel e j mask => mask (e (.inr j))=true ∧
      (mask t=true → ∃ u,t=e (.inr u))

lemma SlotRecipe2039.pivot_entry {m k d : ℕ}
    (Z : Matrix (Fin m) (Fin k) ℂ) (h : Packet.Spark Z)
    (x : SlotRecipe2039 m k d) (t : Fin m) (ok : x.compatible t) :
    x.row Z t=if t=x.pivot then 1 else 0 := by
  cases x with
  | single j => rfl
  | kernel e j mask =>
    rcases ok with ⟨hp,ht⟩
    by_cases hm : mask t=true
    · obtain ⟨u,rfl⟩ := ht hm
      have eq := (normalizedKernel2039_valid Z h e j).2 u
      simp [SlotRecipe2039.row,SlotRecipe2039.pivot,hm,eq]
    · have ht : t≠e (.inr j) := fun hh=>hm (hh ▸ hp)
      simp [SlotRecipe2039.row,SlotRecipe2039.pivot,hm,ht]

def slotMatrix2039 {m k d n : ℕ} (Z : Matrix (Fin m) (Fin k) ℂ)
    (rows : Fin n → SlotRecipe2039 m k d) : Matrix (Fin n) (Fin m) ℂ :=
  fun i=> (rows i).row Z

/-- The exact per-seat owner coefficient rows have a literal private
pivot square. The construction is valid for every actual Spark matrix,
not only a convenient numerical projection. -/
theorem slotMatrix_surj2039 {m k d n : ℕ}
    (Z : Matrix (Fin m) (Fin k) ℂ) (h : Packet.Spark Z)
    (rows : Fin n → SlotRecipe2039 m k d)
    (inj : Function.Injective (fun i=>(rows i).pivot))
    (ok : ∀i j,(rows i).compatible (rows j).pivot) :
    Function.Surjective (slotMatrix2039 Z rows).mulVec := by
  classical
  intro v
  let e : Fin n ↪ Fin m := ⟨fun i=>(rows i).pivot,inj⟩
  refine ⟨Function.extend e v (fun _=>0),?_⟩
  ext i
  change ∑ t,(rows i).row Z t*Function.extend e v (fun _=>0) t = v i
  rw [FACombo.sumExtendMul2039 e (fun t=>(rows i).row Z t) v]
  have eq (j : Fin n) : (rows i).row Z (e j)=if j=i then 1 else 0 := by
    change (rows i).row Z (rows j).pivot=if j=i then 1 else 0
    rw [SlotRecipe2039.pivot_entry Z h _ _ (ok i j)]
    by_cases hji : j=i
    · simp [hji]
    · have hh : (rows j).pivot≠(rows i).pivot := fun h=>hji (inj h)
      simp [hji,hh]
  simp [eq,ite_mul]

/-- Apply the old exact reverse-owner active_step to arbitrary real
main/tail coefficient recipes. The rank of every A(Z) is discharged by the
private-pivot theorem rather than supplied as an additional premise. -/
theorem ownerActiveRecipes2039 {b m k s d : ℕ} {ι : Type*} [Fintype ι]
    {p n : ι→ℕ}
    (B : ∀i,Matrix (Fin (p i)) (Fin k) ℂ)
    (rows : ∀i,Fin (n i)→SlotRecipe2039 m (b-s) d)
    (Brank : ∀i,Function.Surjective (B i).mulVec)
    (inj : ∀i,Function.Injective (fun j=>(rows i j).pivot))
    (ok : ∀i j j',(rows i j).compatible (rows i j').pivot)
    (cap : ∀i,p i+n i≤k)
    (mb : m≤b) (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (Ur : Function.Surjective U.mulVec) (Uf : Packet.farRank (U*Q)) (ks : k≤s) :
    ∃ F Y,Packet.QuotientSplit U F ∧ Packet.Spark (Y*F) ∧
      Function.Surjective Y.mulVec ∧ Packet.farRank (Y*Q) ∧
      ∀i,Function.Surjective (Packet.stackRows (B i)
        (slotMatrix2039 (Y*F) (rows i)*(Y*Q))).mulVec := by
  apply Packet.active_step B (fun Z i=>slotMatrix2039 Z (rows i)) Brank
    (fun Z h i=>slotMatrix_surj2039 Z h (rows i) (inj i) (ok i))
    cap mb U Q Ur Uf ks

#print axioms normalizedKernel2039_valid
#print axioms SlotRecipe2039.pivot_entry
#print axioms slotMatrix_surj2039
#print axioms ownerActiveRecipes2039
end
end RectangularH3.FA2039S
