import AxialMarks40

/-! Labels for a direct star-folding differential test.  The arms at
the k selected labels remain full; auxiliary slots are disjoint only
inside a single auxiliary row. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b r k t : ℕ}

structure Layout52 (a b r k : ℕ) where
  n : ℕ
  t : ℕ
  s : ℕ
  e : ℕ
  A : Fin k ⊕ Fin n ≃ Fin a
  B : Fin k ⊕ ((Fin k ⊕ Fin t) × Fin k) ⊕ Fin s ≃ Fin b
  R : Fin k ⊕ (Fin n × Fin b) ⊕ Fin e ≃ Fin r
  L : Fin e ↪ Fin n × Fin t

theorem layout52 (ha : k≤a) (hb : k+(k+t)*k≤b)
    (hr : k+(a-k)*b≤r) (hex : r≤k+(a-k)*b+(a-k)*t) : Nonempty (Layout52 a b r k) := by
  obtain ⟨L⟩ : Nonempty (Fin (r-(k+(a-k)*b)) ↪ Fin (a-k) × Fin t) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      omega)
  refine ⟨⟨a-k,t,b-(k+(k+t)*k),r-(k+(a-k)*b),Fintype.equivOfCardEq ?_,
    Fintype.equivOfCardEq ?_,Fintype.equivOfCardEq ?_,L⟩⟩ <;>
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] <;> omega


abbrev FCell52 (a b : ℕ) := Fin b × Fin a
def atom52 {u : ℕ} (i : Fin u) : Fin u → ℂ := Pi.single i 1
def outer52 (x : Fin a → ℂ) : (Fin b → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun y j l := y j * x l
  map_add' y z := by funext j l;simp [add_mul]
  map_smul' s y := by funext j l;simp [mul_assoc]

theorem outer_add52 (x y : Fin a → ℂ) (w : Fin b → ℂ) :
    outer52 (x+y) w = outer52 x w + outer52 y w := by
  funext j l
  simp [outer52,mul_add]

theorem outer_expand52 (X : Pair31 a b) :
    ∑ i, outer52 (atom52 i) (fun j => X j i) = X := by
  funext j l
  simp [outer52,atom52,Pi.single_apply,mul_ite]

def foldOp52 (X : Fin a → Fin b → Pair31 a b) : Pair31 a b →ₗ[ℂ] Pair31 a b :=
  ∑ i, ∑ j, ((LinearMap.proj i : (Fin a → ℂ) →ₗ[ℂ] ℂ).comp
    (LinearMap.proj j : Pair31 a b →ₗ[ℂ] (Fin a → ℂ))).smulRight (X i j)

theorem fold_op52 (X : Fin a → Fin b → Pair31 a b) (i : Fin a) (j : Fin b) :
    foldOp52 X (outer52 (atom52 i) (atom52 j)) = X i j := by
  simp only [foldOp52,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.comp_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [outer52,atom52]
    · intro l _ hl
      simp [outer52,atom52,hl]
    · simp
  · intro l _ hl
    exact Finset.sum_eq_zero (fun _ _ => by simp [outer52,atom52,hl])
  · simp

namespace Layout52
variable (D : Layout52 a b r k)

abbrev Group := Fin k ⊕ Fin D.t
abbrev Out := (Fin D.n × Fin b) ⊕ Fin D.e
abbrev Pres := (Fin k × Fin b) ⊕ (Fin D.n × Fin k)
abbrev Wires := D.Pres ⊕ D.Out

def owner : Fin k ↪ Fin r := ⟨fun i => D.R (.inl i),by
  intro i j h
  exact Sum.inl.inj (D.R.injective h)⟩
def out : D.Out ↪ Fin r := ⟨fun o => D.R (.inr o),by
  intro i j h
  exact Sum.inr.inj (D.R.injective h)⟩
abbrev x (i : Fin k) := D.A (.inl i)
abbrev aux (j : Fin D.n) := D.A (.inr j)
abbrev y (i : Fin k) := D.B (.inl i)
abbrev slot (g : D.Group) (i : Fin k) := D.B (.inr (.inl (g,i)))
abbrev spare (s : Fin D.s) := D.B (.inr (.inr s))

def samples (z : Marks25 r a b → ℂ) : D.Wires → Pair31 a b :=
  Sum.elim (Sum.elim
    (fun v => right40 z (D.owner v.1) (atom52 v.2))
    (fun v => outer52 (atom52 (D.aux v.1)) (fun j => z (D.owner v.2,.inr j))))
    (fun o => Radial25 z (D.out o))

def rad (z : Marks25 r a b → ℂ) := Submodule.span ℂ (Set.range (Radial25 z))
def cost (z : Marks25 r a b → ℂ) : D.Wires → Submodule ℂ (Pair31 a b) :=
  Sum.elim (fun _ => rad z) (fun o => rad z ⊔ LinearMap.range (right40 z (D.out o)))

def Controls (z : Marks25 r a b → ℂ) : Prop :=
  ∀ Y : D.Wires → Pair31 a b, ∃ T : Pair31 a b →ₗ[ℂ] Pair31 a b,
    ∀ i, T (D.samples z i) - Y i ∈ D.cost z i

def bundle (g : D.Group) : Fin b → ℂ := ∑ i, atom52 (D.slot g i)

def privateX (j : Fin D.n) (v : Fin b) : Fin a → ℂ :=
  (Sum.elim (fun _ => atom52 (D.aux j))
    (Sum.elim (fun p : D.Group × Fin k => atom52 (D.aux j) + atom52 (D.x p.2))
      (fun _ => atom52 (D.aux j)))) (D.B.symm v)

def privateY (v : Fin b) : Fin b → ℂ :=
  (Sum.elim (fun l => atom52 (D.y l) + D.bundle (.inl l))
    (fun _ => atom52 v)) (D.B.symm v)

def x0 (i : Fin r) : Fin a → ℂ :=
  (Sum.elim (fun l => atom52 (D.x l))
    (Sum.elim (fun p : Fin D.n × Fin b => D.privateX p.1 p.2)
      (fun e => atom52 (D.aux (D.L e).1)))) (D.R.symm i)

def y0 (i : Fin r) : Fin b → ℂ :=
  (Sum.elim (fun l => atom52 (D.y l))
    (Sum.elim (fun p : Fin D.n × Fin b => D.privateY p.2)
      (fun e => D.bundle (.inr (D.L e).2)))) (D.R.symm i)
def z0 (v : Marks25 r a b) : ℂ := Sum.elim (D.x0 v.1) (D.y0 v.1) v.2

theorem special_rad (i : Fin r) : outer52 (D.x0 i) (D.y0 i) ∈ rad D.z0 :=
  Submodule.subset_span (Set.mem_range_self (f:=Radial25 D.z0) i)

theorem private_rad (j : Fin D.n) (v : Fin b) :
    outer52 (D.privateX j v) (D.privateY v) ∈ rad D.z0 := by
  simpa only [x0,y0,Equiv.symm_apply_apply,Sum.elim_inr,Sum.elim_inl] using
    D.special_rad (D.R (.inr (.inl (j,v))))

theorem check_out (o : D.Out) : right40 D.z0 (D.out o) = outer52 (D.x0 (D.out o)) := rfl

theorem check_out_val (o : D.Out) :
    D.samples D.z0 (.inr o) = outer52 (D.x0 (D.out o)) (D.y0 (D.out o)) := rfl

theorem check_pres_row (i : Fin k) (v : Fin b) :
    D.samples D.z0 (.inl (.inl (i,v))) = outer52 (atom52 (D.x i)) (atom52 v) := by
  change outer52 (D.x0 (D.R (.inl i))) (atom52 v) = _
  simp only [x0,Equiv.symm_apply_apply,Sum.elim_inl]

theorem check_pres_col (j : Fin D.n) (i : Fin k) :
    D.samples D.z0 (.inl (.inr (j,i))) = outer52 (atom52 (D.aux j)) (atom52 (D.y i)) := by
  change outer52 _ (D.y0 (D.R (.inl i))) = _
  simp only [y0,Equiv.symm_apply_apply,Sum.elim_inl]

end Layout52
#print axioms layout52
#print axioms fold_op52
#print axioms Layout52.private_rad
#print axioms Layout52.check_pres_col
end
end RectangularH3.FortyEight

/-! At the special marks every target has a lift in the owner rows,
even when some auxiliary relation products coincide.  We only use the
span of actual radial products; independence at this witness is unnecessary. -/
namespace RectangularH3.FortyEight.Layout52
open Module
noncomputable section
variable {a b r k : ℕ} (D : Layout52 a b r k)

def rows : Submodule ℂ (Pair31 a b) where
  carrier := {v | ∀ j l, v l (D.aux j)=0}
  add_mem' := by
    intro x y hx hy j l
    exact (congrArg₂ (· + ·) (hx j l) (hy j l)).trans (zero_add _)
  zero_mem' := by intro j l;rfl
  smul_mem' := by
    intro t x hx j l
    exact (congrArg (fun t' : ℂ => t*t') (hx j l)).trans (mul_zero t)

theorem row_comp (v : Pair31 a b) (hv : v∈D.rows) :
    ∑ i, outer52 (atom52 (D.x i)) (fun l => v l (D.x i)) = v := by
  funext l z
  obtain ⟨i,rfl⟩ := D.A.surjective z
  rcases i with i|j
  · simp [outer52,atom52,Pi.single_apply,x,D.A.injective.eq_iff,mul_ite]
  · have he : v l (D.A (.inr j))=0 := hv j l
    simp [outer52,atom52,Pi.single_apply,x,D.A.injective.eq_iff,he]

theorem owner_sub (i : Fin k) (v : Fin b → ℂ) :
    outer52 (atom52 (D.x i)) v ∈ D.rows := by
  intro j l
  simp [outer52,atom52,Pi.single_apply,x,aux,D.A.injective.eq_iff]

theorem slots_sub (j : Fin D.n) (g : D.Group) (i : Fin k) :
    outer52 (atom52 (D.aux j)) (atom52 (D.slot g i)) ∈ D.rows ⊔ rad D.z0 := by
  have hh := D.private_rad j (D.slot g i)
  simp only [privateX,privateY,slot,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    outer_add52] at hh
  have h₁ : outer52 (atom52 (D.aux j)) (atom52 (D.slot g i)) +
      outer52 (atom52 (D.x i)) (atom52 (D.slot g i)) ∈ D.rows ⊔ rad D.z0 :=
    Submodule.mem_sup_right hh
  exact (Submodule.add_mem_iff_left _ (Submodule.mem_sup_left (D.owner_sub i _))).mp h₁

theorem aux_sub (j : Fin D.n) (l : Fin b) :
    outer52 (atom52 (D.aux j)) (atom52 l) ∈ D.rows ⊔ rad D.z0 := by
  obtain ⟨l,rfl⟩ := D.B.surjective l
  rcases l with i|⟨g,i⟩|s
  · have hh := D.private_rad j (D.y i)
    simp only [privateX,privateY,y,Equiv.symm_apply_apply,Sum.elim_inl,
      map_add,bundle,map_sum] at hh
    have h₂ : ∑ p, outer52 (atom52 (D.aux j)) (atom52 (D.slot (.inl i) p)) ∈
        D.rows ⊔ rad D.z0 :=
      Submodule.sum_mem _ (fun p _ => D.slots_sub j (.inl i) p)
    exact (Submodule.add_mem_iff_left _ h₂).mp (Submodule.mem_sup_right hh)
  · exact D.slots_sub j g i
  · have hh := D.private_rad j (D.spare s)
    simp only [privateX,privateY,spare,Equiv.symm_apply_apply,Sum.elim_inr] at hh
    exact Submodule.mem_sup_right hh

theorem lifted_rows (v : Pair31 a b) :
    ∃ w ∈ D.rows, w-v ∈ rad D.z0 := by
  have hh : v ∈ D.rows ⊔ rad D.z0 := by
    rw [← outer_expand52 v]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨q,rfl⟩ := D.A.surjective i
    rcases q with l|j
    · exact Submodule.mem_sup_left (D.owner_sub l _)
    have he : (fun l => v l (D.aux j)) = ∑ l, v l (D.aux j) • atom52 l := by
      funext l
      simp [atom52,Pi.single_apply,mul_ite]
    change outer52 (atom52 (D.aux j)) (fun l => v l (D.aux j)) ∈ _
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro l _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (D.aux_sub j l)
  obtain ⟨w,hw,u,hu,hu'⟩ := Submodule.mem_sup.mp hh
  refine ⟨w,hw,?_⟩
  rw [← hu',sub_add_eq_sub_sub,sub_self,zero_sub]
  exact Submodule.neg_mem _ hu

#print axioms row_comp
#print axioms aux_sub
#print axioms lifted_rows
end
end RectangularH3.FortyEight.Layout52
