import FourV24PhysicalMark1442
import FourV24PlaneLift1442
import FourV24SideMatrix1442
import FourV24SideMoment1442
import ContactColumns
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- If the two original first-order column families are annihilated,
the full literal receiving-plane side test is annihilated. -/
theorem physical_side_zero1442 {b c r m n D:ℕ}
    (J:Fin m↪Fin r) (H:Fin n↪Fin r) (E:Fin 2↪Fin 4)
    (t:Fin r→ℂ) (ht:Function.Injective (t∘J))
    (x p:Fin r→Fin 4→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ)
    (e₁ e₂:Fin 4→ℂ) (u:ℕ)
    (hx:∀i h,x (J i) h=e₁ h+t (J i)*e₂ h)
    (hp:∀i h,p (J i) h=t (J i)^u*(if E 0=h then 1 else 0))
    (hTarget:∀j h,x (H j) h=∑i:Fin 2,if E i=h then (if i=0 then 1 else t (H j)) else 0)
    (w:Fin D→Fin m→ℂ) (hw:∀j v,∑i:Fin m,w j i*y (J i) v=0)
    (F:TensorIndex 4 b c→ℂ)
    (hBase:∀ a:ArmIndex 4 b c r,dotProduct F (fun i=>tangentMatrix x y z i a)=0)
    (hMark:∀ j i,dotProduct F
      ((tangentMatrix (fun a h=>x a h+p a h) y z-tangentMatrix x y z).mulVec
        (evenDivisorDependency1225 t (Function.extend J (w j) (fun _=>0)) e₂ y z (J i)))=0)
    (hRank:Function.Surjective (sideMatrix1442 (t∘H) (y∘H) (z∘H)
      (t∘J) (fun v i=>y (J i) v) (z∘J) w u).mulVec) :
    planeRestrict1442 E F=0 := by
  classical
  let M:=sideMatrix1442 (t∘H) (y∘H) (z∘H) (t∘J)
      (fun v i=>y (J i) v) (z∘J) w u
  have hI:Function.Injective Mᵀ.mulVec:=
    (Contact.mulVec_injective_iff_transpose_surjective Mᵀ).mpr hRank
  apply hI
  rw [Matrix.mulVec_zero]
  funext a
  change (∑ i,M i a*planeRestrict1442 E F i)=0
  rw [show (∑i,M i a*planeRestrict1442 E F i)=dotProduct (planeRestrict1442 E F) (fun i=>M i a) from by
    unfold dotProduct;apply Finset.sum_congr rfl;intro i _;ring]
  rw [←planeLift_eval1442]
  rcases a with a|⟨h|j,i⟩
  · change dotProduct F (planeLift1442 E (fun p=>tangentMatrix (fun j h=>if h=0 then 1 else t (H j))
      (y∘H) (z∘H) (p.2.1,p.2.2,p.1) a))=0
    exact (congrArg (dotProduct F) (plane_target_col1442 E H (t∘H) x y z hTarget a)).trans (hBase _)
  · change dotProduct F (planeLift1442 E (fun p=>(if p.2.1=h then y (J i) p.2.2 else 0)*z (J i) p.1))=0
    rw [plane_source_col1442 E x y z (J i) h]
    exact hBase _
  · let e:Fin 4→ℂ:=fun h=>if E 0=h then 1 else 0
    let W:=Function.extend J (w j) (fun _=>0)
    let T:TensorIndex 4 b c→ℂ:=fun (h,v,k)=>e h*
      (∑ a:Fin m,evenDivisorCompletedPower1302 (t∘J) i a u*w j a*y (J a) v)*z (J i) k
    let A:TensorIndex 4 b c→ℂ:=fun (h,v,k)=>e h*y (J i) v*z (J i) k
    obtain ⟨_,hAct⟩:=physical_mark_action1442 J t ht x p y z e₁ e₂ e u hx hp w hw j i
    have h:=hMark j i
    change dotProduct F ((tangentMatrix (fun a h=>x a h+p a h) y z-tangentMatrix x y z).mulVec
      (evenDivisorDependency1225 t W e₂ y z (J i)))=0 at h
    change _=T-(evenDivisorCompletedPower1302 t (J i) (J i) u*W (J i)) • A at hAct
    rw [hAct,dotProduct_sub,dotProduct_smul] at h
    have hA : dotProduct F A=0 := by
      have ho:=hBase (J i,.inl (E 0))
      simpa [A,e,tangentMatrix,ite_mul,mul_assoc] using ho
    rw [hA,smul_zero,sub_zero] at h
    have hLift:planeLift1442 E (fun p=>M p (.inr (.inr j,i)))=T := by
      funext ⟨a,v,k⟩
      simp only [planeLift1442,M,sideMatrix1442,sideContact1442,Function.comp_apply]
      rw [Finset.sum_eq_single (0:Fin 2)]
      · simp only [if_true]
        have hm:=side_marked_moment1442 (t∘J) (fun v a=>y (J a) v) w u j i v
        unfold markedMoment1405 at hm
        simp only [Function.comp_apply] at hm
        have hsum:(∑ h ∈ Finset.range u,t (J i)^(u-1-h)*∑ a:Fin m,w j a*t (J a)^h*y (J a) v)=
            ∑ a:Fin m,evenDivisorCompletedPower1302 (t∘J) i a u*w j a*y (J a) v := by
          rw [hm]
          apply Finset.sum_congr rfl
          intro a _
          unfold evenDivisorCompletedPower1302
          simp only [Function.comp_apply]
          ring
        rw [hsum]
        by_cases ha:E 0=a <;> simp [T,e,ha]
      · intro h _ hne
        simp [hne]
      · simp
    rw [hLift]
    exact h

#print axioms physical_side_zero1442
end
end RectangularH3.Four.V24
