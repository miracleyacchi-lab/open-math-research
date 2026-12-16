import PencilHeteroLocal
import PacketTarget

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial RectangularH3.Packet
noncomputable section

variable {G I J : Type*} {W O : G → Type*} {r a b c : ℕ}

def owner (q : (Σ g, O g) ↪ Fin r) (g : G) : O g ↪ Fin r :=
  ⟨fun k => q ⟨g,k⟩,fun x y h => by
    have E := q.injective h
    injection E with E'⟩

def plane [DecidableEq G] (g : G) (v : W g → ℂ) (w : Σ g, W g) : ℂ :=
    if H : w.1 = g then v (H ▸ w.2) else 0

@[simp] theorem plane_same [DecidableEq G] (g : G) (v : W g → ℂ) (w : W g) :
    plane g v ⟨g,w⟩ = v w := by simp [plane]

@[simp] theorem plane_ne [DecidableEq G] {g g' : G} (v : W g → ℂ) (w : W g')
    (h : g' ≠ g) : plane g v ⟨g',w⟩ = 0 := by simp [plane,h]

/-- Gluing affine tangent matrices of different plane dimensions and
different owner counts. The same polynomial parameters serve every plane. -/
theorem grid [Fintype G] [DecidableEq G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [∀ g, Fintype (W g)] [∀ g, DecidableEq (W g)] [∀ g, Fintype (O g)]
    (A : I ≃ Fin a) (B : J ≃ Fin b) (C : (Σ g, W g) ≃ Fin c)
    (q : (Σ g, O g) ↪ Fin r) (mark : ∀ g, O g → W g → ℂ)
    (localFull : ∀ g, ∃ p : Var I J r → ℂ,
      Function.Surjective ((matrix (owner q g) (mark g)).map (eval p)).mulVec) :
    GridSpan a b c r := by
  classical
  obtain ⟨p,hp⟩ := Contact.simultaneous_surjective
    (I := fun g : G => Row I J (W g)) (J := fun g => Col I J (W g) (O g) r)
    (fun g => matrix (owner q g) (mark g)) localFull
  let x : ListOf r a := fun t i => p (t,.inl (A.symm i))
  let y : ListOf r b := fun t j => p (t,.inr (B.symm j))
  let zz (u : Σ g, O g) (l : Fin c) := plane u.1 (mark u.1 u.2) (C.symm l)
  let z : ListOf r c := Function.extend q zz (fun _ _ => 0)
  let S := tangentRows x y z
  let transfer (g : G) (F : Row I J (W g) → ℂ) : Ambient a b c :=
    fun w => plane g (fun l => F (A.symm w.1,B.symm w.2.1,l)) (C.symm w.2.2)
  have own_z (g : G) (k : O g) : z (owner q g k)=zz ⟨g,k⟩ :=
    q.injective.extend_apply _ _ _
  have column_real (g : G) (j : Col I J (W g) (O g) r) :
      transfer g (((matrix (owner q g) (mark g)).map (eval p)).col j) ∈ S := by
    rcases j with (⟨k,i|j⟩|⟨t,l⟩)
    · convert first_mem x y z (owner q g k) (e (A i)) using 1
      funext ⟨i',j',l⟩
      obtain ⟨⟨g',l⟩,rfl⟩ := C.surjective l
      by_cases h : g'=g
      · subst g'
        have h' : A.symm i'=i ↔ i'=A i := A.symm_apply_eq
        by_cases hi : i'=A i <;>
          simp [transfer,Matrix.col_apply,Matrix.map_apply,matrix,y,box,e,own_z,zz,h',hi]
      · simp [transfer,y,box,own_z,zz,h]
    · convert middle_mem x y z (owner q g k) (e (B j)) using 1
      funext ⟨i,j',l⟩
      obtain ⟨⟨g',l⟩,rfl⟩ := C.surjective l
      by_cases h : g'=g
      · subst g'
        have h' : B.symm j'=j ↔ j'=B j := B.symm_apply_eq
        by_cases hj : j'=B j <;>
          simp [transfer,Matrix.col_apply,Matrix.map_apply,matrix,x,box,e,own_z,zz,h',hj]
      · simp [transfer,x,box,own_z,zz,h]
    · convert last_mem x y z t (e (C ⟨g,l⟩)) using 1
      funext ⟨i,j,l'⟩
      obtain ⟨⟨g',l'⟩,rfl⟩ := C.surjective l'
      by_cases h : g'=g
      · subst g'
        by_cases hl : l'=l <;>
          simp [transfer,Matrix.col_apply,Matrix.map_apply,matrix,x,y,box,e,hl]
      · simp [transfer,x,y,box,e,h]
  have transfer_mem (g : G) (F : Row I J (W g) → ℂ) : transfer g F ∈ S := by
    let M := (matrix (owner q g) (mark g)).map (eval p)
    obtain ⟨v,rfl⟩ := hp g F
    have h : transfer g (M.mulVec v) = ∑ j, v j • transfer g (M.col j) := by
      funext ⟨i,j,l⟩
      obtain ⟨⟨g',l⟩,rfl⟩ := C.surjective l
      by_cases h : g'=g
      · subst g'
        simp only [transfer,C.symm_apply_apply,plane_same,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,Matrix.mulVec_apply,dotProduct,Matrix.col_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]; rfl
      · simp [transfer,h,Finset.sum_apply]
    rw [h]
    exact S.sum_mem fun j _ => S.smul_mem _ (column_real g j)
  have H : S=⊤ := by
    apply top_unique
    intro T _
    let part (g : G) (v : Row I J (W g)) := T (A v.1,B v.2.1,C ⟨g,v.2.2⟩)
    have h : T = ∑ g : G, transfer g (part g) := by
      funext ⟨i,j,l⟩
      obtain ⟨⟨g',l⟩,rfl⟩ := C.surjective l
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single g']
      · simp [transfer,part]
      · intro g _ hg
        simp [transfer,hg.symm]
      · simp
    rw [h]
    exact S.sum_mem fun g _ => transfer_mem g (part g)
  exact grid_of_complex (complex_of_top _ _ _ H)

#print axioms grid
end
end RectangularH3.ShortPencil.Hetero
