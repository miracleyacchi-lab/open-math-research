-- DRAFT: not Lean-checked in the rolled-back workspace.
-- The transfer is the actual seven-block interpolation, not seven incompatible
-- independent choices of the rank-one pairs.
import ContactOpen
import ProjectedTangent

namespace RectangularH3.ShortPaper1630
open MvPolynomial
open scoped BigOperators
noncomputable section

abbrev Var (a b r : ℕ) := Fin r × (Fin a ⊕ Fin b)
abbrev Row (a b t : ℕ) := Fin a × Fin b × Fin t
abbrev Col (a b t r p : ℕ) :=
  (Fin p × (Fin a ⊕ Fin b)) ⊕ (Fin r × Fin t)

/-- Actual local B(a,b;t,p,r), with p owners and all r ordinary last arms.
The third-factor coordinates v of the p owners are fixed constants;
only the common original x,y raw parameters vary. -/
def partialMatrix {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (v : Fin p → Fin t → ℂ) :
    Matrix (Row a b t) (Col a b t r p) (MvPolynomial (Var a b r) ℂ)
  | (i,j,k), .inl (u,.inl i') =>
      if i=i' then X (s u,.inr j)*C (v u k) else 0
  | (i,j,k), .inl (u,.inr j') =>
      if j=j' then X (s u,.inl i)*C (v u k) else 0
  | (i,j,k), .inr (u,k') =>
      if k=k' then X (u,.inl i)*X (u,.inr j) else 0

/-- Relabel actual global x/y slots through π. The owner order and v are
unchanged, and only the global third-velocity arm is relabeled. -/
theorem partialMatrix_relabel1630 {a b t r p : ℕ}
    (s₀ s₁ : Fin p ↪ Fin r) (v : Fin p → Fin t → ℂ)
    (π : Equiv.Perm (Fin r)) (hπ : ∀ u, π (s₀ u)=s₁ u)
    (h : ∃ raw : Var a b r → ℂ,
      Function.Surjective ((partialMatrix s₀ v).map (eval raw)).mulVec) :
    ∃ raw : Var a b r → ℂ,
      Function.Surjective ((partialMatrix s₁ v).map (eval raw)).mulVec := by
  classical
  obtain ⟨z,hz⟩ := h
  let z' : Var a b r → ℂ := fun j => z (π.symm j.1,j.2)
  let E : Col a b t r p ≃ Col a b t r p :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr π (Equiv.refl _))
  let M₀ := (partialMatrix s₀ v : Matrix (Row a b t) (Col a b t r p) _).map (eval z)
  let M₁ := (partialMatrix s₁ v : Matrix (Row a b t) (Col a b t r p) _).map (eval z')
  have hM (i : Row a b t) (col : Col a b t r p) : M₁ i (E col)=M₀ i col := by
    rcases i with ⟨i,j,k⟩
    rcases col with ⟨u,l|l⟩|⟨u,l⟩ <;>
      simp [M₁,M₀,E,partialMatrix,Matrix.map_apply,z',← hπ,apply_ite] <;> split <;> simp_all
  refine ⟨z',?_⟩
  change Function.Surjective M₁.mulVec
  intro w
  obtain ⟨u,hu⟩ := hz w
  refine ⟨fun j => u (E.symm j),?_⟩
  funext i
  rw [← congrFun hu i]
  simp only [Matrix.mulVec_apply,dotProduct]
  apply Fintype.sum_equiv E.symm
  intro j
  change M₁ i j * u (E.symm j) = M₀ i (E.symm j) * u (E.symm j)
  rw [← hM i (E.symm j),Equiv.apply_symm_apply]

def localOwner {n p r : ℕ} (q : (Fin n × Fin p) ↪ Fin r) (g : Fin n) :
    Fin p ↪ Fin r :=
  ⟨fun i => q (g,i),fun _ _ h => (Prod.mk.inj (q.injective h)).2⟩

/-- One common principal-open intersection supplies x,y simultaneously.
Every first/middle column is supported on its owner's actual third block;
each ordinary last column acts in exactly the chosen third block. -/
theorem grid_of_partial_owner_blocks1630 {a b t n p r : ℕ}
    (q : (Fin n × Fin p) ↪ Fin r) (v : Fin p → Fin t → ℂ)
    (hlocal : ∀ g : Fin n, ∃ z : Var a b r → ℂ,
       Function.Surjective ((partialMatrix (localOwner q g) v).map (eval z)).mulVec) :
    GridSpan a b (n*t) r := by
  classical
  obtain ⟨raw,hraw⟩ := Contact.simultaneous_surjective
    (I := fun _ : Fin n => Row a b t) (J := fun _ => Col a b t r p)
    (fun g => partialMatrix (localOwner q g) v) hlocal
  let C : (Fin n × Fin t) ≃ Fin (n*t) := Fintype.equivFinOfCardEq (by simp)
  let x : Fin r → Fin a → ℂ := fun u i => raw (u,.inl i)
  let y : Fin r → Fin b → ℂ := fun u j => raw (u,.inr j)
  let zz (u : Fin n × Fin p) (l : Fin (n*t)) :=
    if (C.symm l).1=u.1 then v u.2 (C.symm l).2 else 0
  let z : Fin r → Fin (n*t) → ℂ := Function.extend q zz (fun _ _ => 0)
  let G := tangentMatrix x y z
  let S := LinearMap.range G.mulVecLin
  have col_mem (j : ArmIndex a b (n*t) r) : G.col j ∈ S := by
    change G.col j ∈ LinearMap.range G.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  let transfer (g : Fin n) (F : Row a b t → ℂ) : TensorIndex a b (n*t) → ℂ :=
    fun w => if (C.symm w.2.2).1=g then F (w.1,w.2.1,(C.symm w.2.2).2) else 0
  have own_z (g : Fin n) (j : Fin p) : z (localOwner q g j)=zz (g,j) :=
    q.injective.extend_apply _ _ _
  have column_real (g : Fin n) (j : Col a b t r p) :
      transfer g (((partialMatrix (localOwner q g) v).map (eval raw)).col j) ∈ S := by
    rcases j with ⟨k,i|j⟩|⟨u,l⟩
    · convert col_mem (localOwner q g k,.inl i) using 1
      funext ⟨i',j',l⟩
      simp only [transfer,Matrix.col_apply,Matrix.map_apply,partialMatrix,apply_ite,map_zero,
        map_mul,eval_X,eval_C,G,tangentMatrix,y,own_z,zz]
      by_cases ha : (C.symm l).1=g <;> by_cases hb : i'=i <;> simp_all
    · convert col_mem (localOwner q g k,.inr (.inl j)) using 1
      funext ⟨i,j',l⟩
      simp only [transfer,Matrix.col_apply,Matrix.map_apply,partialMatrix,apply_ite,map_zero,
        map_mul,eval_X,eval_C,G,tangentMatrix,x,own_z,zz]
      by_cases ha : (C.symm l).1=g <;> by_cases hb : j'=j <;> simp_all
    · convert col_mem (u,.inr (.inr (C (g,l)))) using 1
      funext ⟨i,j,t'⟩
      simp only [transfer,Matrix.col_apply,Matrix.map_apply,partialMatrix,apply_ite,map_zero,
        map_mul,eval_X,G,tangentMatrix,x,y]
      have hh : C (g,l)=t' ↔ C.symm t'=(g,l) := by
        rw [eq_comm]
        exact C.symm_apply_eq.symm
      simp only [hh]
      by_cases ha : (C.symm t').1=g <;> by_cases hb : (C.symm t').2=l <;>
        simp [Prod.ext_iff,ha,hb]
  have transfer_mem (g : Fin n) (F : Row a b t → ℂ) : transfer g F ∈ S := by
    let M := (partialMatrix (localOwner q g) v : Matrix (Row a b t) (Col a b t r p) _).map (eval raw)
    obtain ⟨w,rfl⟩ := hraw g F
    have hh : transfer g (M.mulVec w)=∑ j,w j • transfer g (M.col j) := by
      funext u
      simp only [transfer,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_apply,
        dotProduct,Matrix.col_apply]
      split
      · apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm];rfl
      · simp
    rw [hh]
    exact S.sum_mem fun j _ => S.smul_mem _ (column_real g j)
  have htop : S=⊤ := by
    apply top_unique
    intro T _
    have hh : T=∑ g : Fin n, transfer g (fun (i,j,l)=>T (i,j,C (g,l))) := by
      funext ⟨i,j,l⟩
      simp [transfer,Finset.sum_apply]
    rw [hh]
    exact S.sum_mem fun g _ => transfer_mem g (fun (i,j,l)=>T (i,j,C (g,l)))
  exact grid_of_complex (complexSpan_of_tangent_matrix x y z (LinearMap.range_eq_top.mp htop))

/-- Explicit owner roster for the seven equal blocks; row j of block g reads
the original global pair label 8*g+j. -/
def sevenOwner1630 : (Fin 7 × Fin 8) ↪ Fin 56 :=
  ⟨fun u => ⟨8*u.1.val+u.2.val, by omega⟩,by
    intro u v h
    have hU := u.2.isLt
    have hV := v.2.isLt
    have hv := congrArg Fin.val h
    change 8*u.1.val+u.2.val = 8*v.1.val+v.2.val at hv
    apply Prod.ext <;> apply Fin.ext <;> omega⟩

def firstEight1630 : Fin 8 ↪ Fin 56 := localOwner sevenOwner1630 ⟨0,by decide⟩

def sevenOwnerEquiv1630 : (Fin 7 × Fin 8) ≃ Fin 56 :=
  Equiv.ofBijective sevenOwner1630 ⟨sevenOwner1630.injective,by
    intro k
    have hk := k.isLt
    refine ⟨(⟨k.val/8,by omega⟩,⟨k.val%8,by omega⟩),?_⟩
    apply Fin.ext
    change 8*(k.val/8)+k.val%8=k.val
    omega⟩

/-- The exact remaining numeric input is one local complex full-row-rank
witness, with the same fixed v for each block.  The seven owner relabelings
are permutations, not seven independent choices of the original pairs. -/
theorem grid_62021_of_one_partial1630 (v:Fin 8 → Fin 3 → ℂ)
    (h : ∃ raw : Var 6 20 56 → ℂ,
      Function.Surjective ((partialMatrix firstEight1630 v).map (eval raw)).mulVec) :
    GridSpan 6 20 21 56 := by
  apply grid_of_partial_owner_blocks1630 (n:=7) sevenOwner1630 v
  intro g
  let π : Equiv.Perm (Fin 56) := sevenOwnerEquiv1630.symm.trans
    ((Equiv.prodCongr (Equiv.swap (0 : Fin 7) g) (Equiv.refl (Fin 8))).trans sevenOwnerEquiv1630)
  have hπ : ∀ u, π (firstEight1630 u)=localOwner sevenOwner1630 g u := by
    intro u
    change sevenOwnerEquiv1630 ((Equiv.swap (0 : Fin 7) g) (sevenOwnerEquiv1630.symm
      (sevenOwnerEquiv1630 ((0 : Fin 7),u))).1,
      (sevenOwnerEquiv1630.symm (sevenOwnerEquiv1630 ((0 : Fin 7),u))).2) =
      sevenOwnerEquiv1630 (g,u)
    simp
  exact partialMatrix_relabel1630 _ _ _ π hπ h

end
#print axioms grid_62021_of_one_partial1630
end RectangularH3.ShortPaper1630
