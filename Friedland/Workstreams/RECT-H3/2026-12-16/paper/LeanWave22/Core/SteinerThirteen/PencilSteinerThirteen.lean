import PencilSteinerGrid
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.ShortPencil.Steiner
open Finset
noncomputable section

abbrev R13 := ZMod 13

def base13 : Bool → List R13
  | false => [0,1,4]
  | true => [0,2,7]

def shifted13 (b : Bool) (u : R13) : Finset (Fin 13) :=
  ((base13 b).map (fun x : R13 => (show Fin 13 from x+u))).toFinset

def cyclic13 (i : Fin 26) : Finset (Fin 13) :=
  let u : R13 := (⟨i.val % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13)
  shifted13 (decide (13 ≤ i.val)) u

def index13 (b : Bool) (u : Fin 13) : Fin 26 :=
  ⟨u.val+(if b then 13 else 0), by have := u.isLt; cases b <;> simp <;> omega⟩

theorem translated13 (b : Bool) (u : Fin 13) :
    cyclic13 (index13 b u) = shifted13 b u := by
  obtain ⟨v,h⟩ := u
  unfold cyclic13 index13
  cases b
  · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
    rw [show (decide (13≤v))=false by exact decide_eq_false (by omega)]
    have E : (⟨v%13,by omega⟩ : Fin 13)=⟨v,h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    rw [E]
  · simp only [if_true]
    rw [show (decide (13≤v+13))=true by exact decide_eq_true (by omega)]
    have E : (⟨(v+13)%13,by omega⟩ : Fin 13)=⟨v,h⟩ := Fin.ext (by change (v+13)%13 = v; omega)
    rw [E]

def witness13 (d : R13) : Bool × R13 × R13 × R13 :=
  ![(false,0,0,0),(false,0,1,4),(true,0,2,7),(false,1,4,0),
    (false,0,4,1),(true,2,7,0),(true,7,0,2),(true,0,7,2),
    (true,7,2,0),(false,4,0,1),(false,4,1,0),(true,2,0,7),(false,1,0,4)] d

theorem witness13_ok : ∀ d : R13, d≠0 →
    let (b,u,v,w) := witness13 d
    List.Perm (base13 b) [u,v,w] ∧ v-u=d ∧ u≠w ∧ v≠w := by decide +kernel

theorem cyclic13_cover (i j : Fin 13) (h : i≠j) :
    ∃ ℓ k, cyclic13 ℓ = {i,j,k} ∧ i≠k ∧ j≠k := by
  change ∃ (ℓ : Fin 26) (k : R13), cyclic13 ℓ = {i,j,k} ∧ i≠k ∧ j≠k
  let x : R13 := i
  let y : R13 := j
  have hne : y-x≠0 := sub_ne_zero.mpr h.symm
  have H := witness13_ok _ hne
  rcases hw : witness13 (y-x) with ⟨b,u,v,w⟩
  rw [hw] at H
  obtain ⟨hb,hd,huw,hvw⟩ := H
  let t := x-u
  have hu : u+t=x := by dsimp [t]; ring
  have hv : v+t=y := by dsimp [t]; linear_combination hd
  have hiw : i≠w+t := fun H => huw (add_right_cancel (hu.trans H))
  have hjw : j≠w+t := fun H => hvw (add_right_cancel (hv.trans H))
  refine ⟨index13 b t,w+t,?_,hiw,hjw⟩
  have E : cyclic13 (index13 b t) = shifted13 b t := translated13 b t
  have H := List.toFinset_eq_of_perm _ _ (hb.map (fun p : R13 => (show Fin 13 from p+t)))
  rw [E]
  unfold shifted13
  rw [H]
  change ([(show Fin 13 from u+t),(show Fin 13 from v+t),(show Fin 13 from w+t)] : List (Fin 13)).toFinset =
    {i,j,(show Fin 13 from w+t)}
  have Hlist : ([(show Fin 13 from u+t),(show Fin 13 from v+t),(show Fin 13 from w+t)] : List (Fin 13)) =
      [i,j,(show Fin 13 from w+t)] := by
    rw [show (show Fin 13 from u+t)=i from hu,show (show Fin 13 from v+t)=j from hv]
  rw [Hlist]
  let v' : Fin 13 := w+t
  change ([i,j,v'] : List (Fin 13)).toFinset = ({i,j,v'} : Finset (Fin 13))
  rw [List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,List.toFinset_nil,insert_empty_eq]

def thirteen : Design 13 26 := ⟨cyclic13,cyclic13_cover,by decide⟩

theorem grid_thirteen {d f n r : ℕ} (hmark : 13*n≤r)
    (hcost : 3*((13+3*d)*(13+3*f))≤3*r+13*L (13+3*d) (13+3*f)) :
    GridSpan (13+3*d) (13+3*f) (3*n) r :=
  grid_design (s:=4) (by decide) thirteen (by rwa [Nat.mul_comm]) hcost

#print axioms grid_thirteen
end
end RectangularH3.ShortPencil.Steiner
