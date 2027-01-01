import U2Move81
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}

abbrev Tx82 (k l:ℕ):=Fin k → Fin l → ℂ
variable {v w u:ℕ}

def strip82 (v l:ℕ):Tx82 (v+1) l →ₗ[ℂ] Tx82 v l :=
  LinearMap.funLeft ℂ (Fin l→ℂ) Fin.castSucc

def spin82 (v:ℕ) (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)) :
    Tx82 v l ≃ₗ[ℂ] Tx82 v l where
  toFun y i:=g (y i)
  invFun z i:=g.symm (z i)
  left_inv y:=by funext i;exact g.symm_apply_apply _
  right_inv y:=by funext i;exact g.apply_symm_apply _
  map_add' y z:=by funext i;exact map_add g _ _
  map_smul' c y:=by funext i;exact map_smul g _ _

def insert82 (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)) :
    (Fin (v+1)→ℂ)→ₗ[ℂ](Fin (u+1)→ℂ) where
  toFun y:=Fin.cons (y (Fin.last v)) (f (y ∘ Fin.castSucc))
  map_add' y z:=by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>
      simp only [Pi.add_apply,Fin.cons_succ]
      exact congrFun (map_add f (y ∘ Fin.castSucc) (z ∘ Fin.castSucc)) i
  map_smul' c y:=by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>
      simp only [Pi.smul_apply,Fin.cons_succ,RingHom.id_apply]
      exact congrFun (map_smul f c (y ∘ Fin.castSucc)) i

theorem insert_inj82 {f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)} (hf:Function.Injective f):
    Function.Injective (insert82 f):=by
  intro a b h
  have ht:f (a ∘ Fin.castSucc)=f (b ∘ Fin.castSucc):=by
    funext i
    simpa only [insert82,LinearMap.coe_mk,AddHom.coe_mk,Fin.cons_succ] using congrFun h i.succ
  funext i
  cases i using Fin.lastCases with
  | last=>exact congrFun h 0
  | cast i=>exact congrFun (hf ht) i

def last82 (v l:ℕ) : Tx82 (v+1) l→ₗ[ℂ](Fin l→ℂ):=LinearMap.proj (Fin.last v)
def slice82 (A:Submodule ℂ (Tx82 (v+1) l)) :=
  (A ⊓ LinearMap.ker (strip82 v l)).map (last82 v l)

theorem slice_dim82 (A:Submodule ℂ (Tx82 (v+1) l)) :
    finrank ℂ (A.map (strip82 v l)) + finrank ℂ (slice82 A) ≤ finrank ℂ A:=by
  rw [←proj81 (strip82 v l) A]
  exact Nat.add_le_add_left (Submodule.finrank_map_le _ _) _

def placed82 (A:Submodule ℂ (Tx82 (v+1) l)) (B:Submodule ℂ (Tx82 (w+1) l))
    (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)) :=
  A.map (rowMap (insert82 (embL v w))) ⊓
    (B.map (spin82 (w+1) g).toLinearMap).map (rowMap (insert82 (embR v w)))

def after82 (u l:ℕ):Tx82 (u+1) l→ₗ[ℂ]Tx82 u l:=LinearMap.funLeft ℂ (Fin l→ℂ) Fin.succ

theorem after_insert82 (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)) (y:Tx82 (v+1) l) :
    after82 u l (rowMap (insert82 f) y) = rowMap f (strip82 v l y):=by
  funext i j
  exact Fin.cons_succ (α:=fun _ : Fin (u+1)=>ℂ) (y (Fin.last v) j) (f fun t=>y t.castSucc j) i

theorem overlap82 (A:Submodule ℂ (Tx82 (v+1) l)) (B:Submodule ℂ (Tx82 (w+1) l))
    (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)) (t:Tx82 (v+w+1) l) (h:t∈placed82 A B g) :
    after82 (v+w) l t=0 ∧ t 0∈slice82 A ⊓ (slice82 B).map g.toLinearMap:=by
  obtain ⟨⟨y,hy,ey⟩,_,⟨z,hz,rfl⟩,ez⟩:=h
  have hh:after82 (v+w) l t=0:=by
    apply Submodule.disjoint_def.mp (range_rowMap_disjoint v w l)
    · rw [←ey,after_insert82];exact LinearMap.mem_range_self _ _
    rw [←ez,after_insert82];exact LinearMap.mem_range_self _ _
  refine ⟨hh,⟨y,⟨hy,?_⟩,?_⟩,⟨last82 w l z,⟨z,⟨hz,?_⟩,rfl⟩,?_⟩⟩
  · rw [←ey,after_insert82] at hh
    exact (rowMap_injective _ (embL_injective v w)) (hh.trans (map_zero _).symm)
  · rw [←ey];rfl
  · rw [←ez,after_insert82] at hh
    have h0:=rowMap_injective _ (embR_injective v w) (hh.trans (map_zero _).symm)
    change strip82 w l z=0
    funext i
    exact g.injective ((congrFun h0 i).trans (map_zero g).symm)
  rw [←ez];rfl

#print axioms overlap82
end
end RectangularH3.U2Jan
