import FourMaskedGale1059

namespace RectangularH3.Four.Multirow
open scoped BigOperators
open Nodal Gale
noncomputable section

def xCoord1059 : Fin 7→Fin 4→ℂ :=
  ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],
    ![0,1,0,0],![0,0,1,0],![0,0,0,1]]
def yCoord1059 : Fin 7→Fin 3→ℂ :=
  ![![1,0,0],![0,1,0],![0,1,0],![0,1,0],![0,0,1],![0,0,1],![0,0,1]]

/-- A selected native label has zero Ann generically, with its own
    marked coordinate and the other six native radial pure coordinates.
    No foreign points are needed for this local witness. -/
theorem native_single_masked_witness1059 {R : Type*} [Fintype R]
    (own : R→Prop) [DecidablePred own] (native : Fin 7↪R)
    (hn : ∀ q, own (native q)) (q : Fin 7) :
    ∃ x : R→Fin 4→ℂ, ∃ y : R→Fin 3→ℂ,
      GaleDirect (fun (_ : Fin 1)=>native q) (fun (_ : Fin 0) (_ : Fin 1)=>0)
        x (fun p j=>if own p then y p j else 0) := by
  classical
  let e : Fin 7↪R := (Equiv.swap (0:Fin 7) q).toEmbedding.trans native
  have h0 : e 0=native q := by simp [e]
  let x := Function.extend e xCoord1059 0
  let y := Function.extend e yCoord1059 0
  have hxe (k : Fin 7) : x (e k)=xCoord1059 k := e.injective.extend_apply _ _ _
  have hye (k : Fin 7) : y (e k)=yCoord1059 k := e.injective.extend_apply _ _ _
  have he (k : Fin 7) : own (e k) := hn _
  refine ⟨x,y,?_⟩
  intro F hF _
  have hh1 := (hF 0).2.1
  rw [←h0] at hh1
  have hrow (i : Fin 4) : F 0 0 i=0 := by
    simpa [he 0,hye 0,yCoord1059,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] using hh1 i
  have hh2 := (hF 0).2.2
  rw [←h0] at hh2
  have hcol (j : Fin 3) : F 0 j 0=0 := by
    simpa [hxe 0,xCoord1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] using hh2 j
  have hrad (k : Fin 7) := (hF 0).1 (e k)
  have H (k : Fin 7) :
      ∑ j, yCoord1059 k j * (∑ i, xCoord1059 k i * F 0 j i)=0 := by
    simpa [he k,hxe k,hye k] using hrad k
  have hx1 : xCoord1059 1=![0,1,0,0] := rfl
  have hy1 : yCoord1059 1=![0,1,0] := rfl
  have h1 := H 1
  rw [hx1,hy1] at h1
  have e11 : F 0 1 1=0 := by simpa [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] using h1
  have hx2 : xCoord1059 2=![0,0,1,0] := rfl
  have hy2 : yCoord1059 2=![0,1,0] := rfl
  have h2 := H 2
  rw [hx2,hy2] at h2
  have e12 : F 0 1 2=0 := by simpa [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] using h2
  have hx3 : xCoord1059 3=![0,0,0,1] := rfl
  have hy3 : yCoord1059 3=![0,1,0] := rfl
  have h3 := H 3
  rw [hx3,hy3] at h3
  have e13 : F 0 1 3=0 := by simpa [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] using h3
  have hx4 : xCoord1059 4=![0,1,0,0] := rfl
  have hy4 : yCoord1059 4=![0,0,1] := rfl
  have h4 := H 4
  rw [hx4,hy4] at h4
  have e21 : F 0 2 1=0 := by simpa [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] using h4
  have hx5 : xCoord1059 5=![0,0,1,0] := rfl
  have hy5 : yCoord1059 5=![0,0,1] := rfl
  have h5 := H 5
  rw [hx5,hy5] at h5
  have e22 : F 0 2 2=0 := by simpa [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] using h5
  have hx6 : xCoord1059 6=![0,0,0,1] := rfl
  have hy6 : yCoord1059 6=![0,0,1] := rfl
  have h6 := H 6
  rw [hx6,hy6] at h6
  have e23 : F 0 2 3=0 := by simpa [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] using h6
  intro t
  fin_cases t
  funext j i
  fin_cases j <;> fin_cases i <;> first | exact hrow _ | exact hcol _ | assumption

#print axioms native_single_masked_witness1059
end
end RectangularH3.Four.Multirow
