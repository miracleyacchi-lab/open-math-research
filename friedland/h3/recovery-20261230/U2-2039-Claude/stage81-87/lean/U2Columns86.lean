import U2Eq82Proof85
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}

def column86 (K:ℕ) (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)):Tx82 K v→ₗ[ℂ]Tx82 K u where
  toFun y i:=f (y i)
  map_add' y z:=by funext i;exact map_add f _ _
  map_smul' c y:=by funext i;exact map_smul f _ _

theorem column_inj86 (K:ℕ) {f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)} (hf:Function.Injective f):
    Function.Injective (column86 K f):=by
  intro y z h
  funext i
  exact hf (congrFun h i)

theorem column_ds86 (K v w:ℕ):
    Disjoint (LinearMap.range (column86 K (embL v w))) (LinearMap.range (column86 K (embR v w))):=by
  rw [Submodule.disjoint_def]
  rintro _ ⟨y,rfl⟩ ⟨z,h⟩
  funext i j
  refine Fin.addCases (fun q=>?_) (fun q=>?_) j
  · exact (congrFun (congrFun h i) (Fin.castAdd w q)).symm.trans
      (by simp [column86,embR,Fin.append_left])
  simp [column86,embL,Fin.append_right]

theorem tensor86 (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)) (y:Fin K→ℂ) (z:Fin v→ℂ):
    column86 K f (tensor y z)=tensor y (f z):=by
  funext i
  exact map_smul f (y i) z

namespace Pack77
def third (a:Pack77 P d K v ℂ) (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)):Pack77 P d K u ℂ :=
  ⟨a.s,a.v,a.Y,fun i=>f (a.z i),a.W⟩

theorem third_space (a:Pack77 P d K v ℂ) (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)):
    a.space.map (column86 K f)=(a.third f).space:=by
  unfold space
  rw [Submodule.map_span]
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨_,(⟨h,rfl⟩|⟨h,t,ht,rfl⟩),rfl⟩
    · exact .inl ⟨h,tensor86 f _ _⟩
    exact .inr ⟨h,t,ht,tensor86 f _ _⟩
  apply span_mono
  rintro _ (⟨h,rfl⟩|⟨h,t,ht,rfl⟩)
  · exact ⟨_,.inl ⟨h,rfl⟩,tensor86 f _ _⟩
  exact ⟨_,.inr ⟨h,t,ht,rfl⟩,tensor86 f _ _⟩

theorem single86 (hp:d+1≤P) (K l:ℕ):
    ∃a:Pack77 P d K l ℂ,Function.Injective a.s ∧ Abound K l P (d+1)≤finrank ℂ a.space:=by
  obtain ⟨a,b,h,_,r⟩:=alone84 hp K l
  rw [nil84] at r
  exact ⟨a,h,r⟩

theorem cols86 (hp:d+1≤P) (hq:e+1≤Q) (x v w:ℕ):
    Achieved P d Q e x (v+w) (Abound x v P (d+1)+Abound x w Q (e+1)):=by
  obtain ⟨a,ha,ra⟩:=single86 hp x v
  obtain ⟨b,hb,rb⟩:=single86 hq x w
  refine ⟨a.third (embL v w),b.third (embR v w),ha,hb,?_⟩
  unfold dimension
  rw [span_union]
  change _≤finrank ℂ ↥((a.third _).space ⊔ (b.third _).space)
  rw [←third_space,←third_space]
  have ds:Disjoint (a.space.map (column86 x (embL v w))) (b.space.map (column86 x (embR v w))):=
    (column_ds86 x v w).mono (by rintro _ ⟨t,_,rfl⟩;exact ⟨t,rfl⟩) (by rintro _ ⟨t,_,rfl⟩;exact ⟨t,rfl⟩)
  have sr:=Submodule.finrank_sup_add_finrank_inf_eq (a.space.map (column86 x (embL v w)))
    (b.space.map (column86 x (embR v w)))
  rw [ds.eq_bot,finrank_bot,Nat.add_zero,
    ←(Submodule.equivMapOfInjective _ (column_inj86 x (embL_injective v w)) a.space).finrank_eq,
    ←(Submodule.equivMapOfInjective _ (column_inj86 x (embR_injective v w)) b.space).finrank_eq] at sr
  exact (Nat.add_le_add ra rb).trans sr.symm.le

theorem small86 (hp:d+1≤P) (hq:e+1≤Q) (hx:x≤d+1) (hx':x≤e+1) (l:ℕ):
    Achieved P d Q e x l (x*min l (P+Q)):=by
  have aux {n p:ℕ} (h:x≤n) (k:ℕ):Abound x k p n=x*min k p:=by
    unfold Abound
    split
    · rename_i h0
      rcases h0 with rfl|rfl <;> simp
    rw [if_pos (Or.inr h),min_eq_left h]
  let i:=min l P
  have hi:i+(l-i)=l:=by unfold i;omega
  have h:=cols86 hp hq x i (l-i)
  rw [hi,aux hx,aux hx',←Nat.mul_add,show min i P + min (l-i) Q=min l (P+Q) by unfold i;omega] at h
  exact h

#print axioms cols86
#print axioms small86
end Pack77
end
end RectangularH3.U2Jan
