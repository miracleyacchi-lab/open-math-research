import CoreFanHigherActualShape350
import CoreFanHigherAmbientShape440
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section
theorem canonical_private_input_frame_scratch {E B : ℕ} (hBE : B≤E) :
    ∃ (F : Matrix (Fin E) (Fin B) ℂ) (P : Matrix (Fin B) (Fin E) ℂ), P*F=1 := by
  classical
  let e := Fin.castLEEmb hBE
  let F : Matrix (Fin E) (Fin B) ℂ := Matrix.of fun i j => if i=e j then 1 else 0
  refine ⟨F,F.transpose,?_⟩
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,F,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.one_apply]
  simp only [e.injective.eq_iff]

theorem canonical_high_physical_axes_scratch {a b c q d : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b+max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉)
    (hh : (deficit a b c+(b-(q+2))-1)/(b-(q+2))=q+1)
    (hd : d+1=b-(q+2)) :
    let p := 2*q+1
    let k := q+2
    let E := deficit a b c
    let r := expected a b c
    ∃ (_e₁ : Fin a ≃ HigherFirst432 p (a-p) ) (_e₂ : Fin b ≃ HigherSecond432 k d)
      (_e : Fin r ⊕ Fin E ≃ HigherFirst432 p (a-p) × HigherSecond432 k d)
      (F : FanPrivate344 (HigherMarked365 q) (Fin E) (Fin (d+1)))
      (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ),
      (∀ i, P i*F i=1) ∧
      ∃ κ : ℕ, Nonempty (range (fanPrivateProject344 F P) ≃ₗ[ℂ] (Fin κ → ℂ)) := by
  classical
  dsimp only
  have hn := fan_actual_higher_shape350 s ha hA hb hc he hq hh
  dsimp only at hn
  have hp : 2*q+1≤a := hn.2.2.2.2.2.2.2.2.2.1.le
  have hk : q+2≤b := by omega
  have hx : 2*q+1+(a-(2*q+1))=a := Nat.add_sub_of_le hp
  have hy : q+2+(d+1)=b := by omega
  have hbE : d+1≤deficit a b c := by omega
  let e₁ : Fin a ≃ HigherFirst432 (2*q+1) (a-(2*q+1)) :=
    Fintype.equivOfCardEq (by simp [HigherFirst432,hx])
  let e₂ : Fin b ≃ HigherSecond432 (q+2) d :=
    Fintype.equivOfCardEq (by simp [HigherSecond432,hy])
  obtain ⟨e⟩ := higher_ambient_equiv440 (b:=b) (c:=c) ha hp hk hd
  obtain ⟨F,P,hP⟩ := canonical_private_input_frame_scratch hbE
  let R := range (fanPrivateProject344 (fun _ : HigherMarked365 q => F) (fun _ => P))
  exact ⟨e₁,e₂,e,fun _ => F,fun _ => P,fun _ => hP,finrank ℂ R,⟨(Module.finBasis ℂ R).equivFun⟩⟩

#print axioms canonical_private_input_frame_scratch
#print axioms canonical_high_physical_axes_scratch
end
end RectangularH3.FortyEight.SmallWide
