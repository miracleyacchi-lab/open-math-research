import WideChain32
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! An arbitrary-length pure chart using a bidiagonal chain. Its y-arm
vectors are points at each coordinate and one shared final point. Its
z-arm vectors are individual coordinate pairs and adjacent edges. -/
namespace RectangularH3.Wide29.Chain
open scoped BigOperators
noncomputable section
variable {q d : ℕ}

abbrev Y (d : ℕ) := Fin d ⊕ Fin 1
abbrev Z (q : ℕ) := Fin q ⊕ Fin (q-1)

def axis (u v : ℂ) (i : Fin 3) : ℂ := if i=0 then -u else if i=1 then -v else 1
def rowX : Y d → Fin 3 → ℂ
  | .inl t => axis t.val ((t.val:ℂ)-1)
  | .inr _ => axis d ((d:ℂ)-1)
def rowZ : Y d → Fin d → ℂ
  | .inl t,k => if k=t then 1 else 0
  | .inr _,_ => 1
def edgeL (e : Fin (q-1)) : Fin q := ⟨e.val,by omega⟩
def edgeR (e : Fin (q-1)) : Fin q := ⟨e.val+1,by omega⟩
def colX : Z q → Fin 3 → ℂ
  | .inl t => axis t.val t.val
  | .inr e => axis (edgeL e).val (edgeR e).val
def colY : Z q → Fin q → ℂ
  | .inl t,j => if j=t then 1 else 0
  | .inr e,j => (if j=edgeL e then 1 else 0) + (if j=edgeR e then 1 else 0)

theorem axis_sum (T : Fin 3 → ℂ) (u v : ℂ) :
    ∑ i, T i * axis u v i = T 2-u*T 0-v*T 1 := by
  simp [Fin.sum_univ_succ,axis]
  ring

theorem pencil_zero (hq : 0<q) (hd : d≤q) (T : Fin 3 × Fin q × Fin d → ℂ)
    (hb : ∀ (t : Y d) (j : Fin q), ∑ k, (∑ i,T (i,j,k)*rowX t i)*rowZ t k=0)
    (hc : ∀ (t : Z q) (k : Fin d), ∑ j, (∑ i,T (i,j,k)*colX t i)*colY t j=0) :
    T=0 := by
  let f := fun j k => T (0,j,k)
  let g := fun j k => T (1,j,k)
  let h := fun j k => T (2,j,k)
  have hs (j : Fin q) (k : Fin d) (u v : ℂ) :
      ∑ i, T (i,j,k)*axis u v i = h j k-u*f j k-v*g j k :=
    axis_sum (fun i => T (i,j,k)) u v
  have diag (j : Fin q) (k : Fin d) :
      h j k = (j.val:ℂ)*f j k+(j.val:ℂ)*g j k := by
    have H := hc (.inl j) k
    simp [colX,colY,hs,mul_ite] at H
    linear_combination H
  have edge (j l : Fin q) (hj : j.val+1=l.val) (k : Fin d) : g j k=f l k := by
    let e : Fin (q-1) := ⟨j.val,by omega⟩
    have hL : edgeL e=j := Fin.ext rfl
    have hR : edgeR e=l := Fin.ext hj
    have H := hc (.inr e) k
    simp [colX,colY,hs,hL,hR,mul_add,Finset.sum_add_distrib,mul_ite] at H
    rw [diag j k,diag l k,←hj,Nat.cast_add,Nat.cast_one] at H
    linear_combination -H
  have rel (j : Fin q) (k : Fin d) (u : ℂ) :
      h j k-u*f j k-(u-1)*g j k =
        ((j.val:ℂ)-u)*f j k + ((j.val:ℂ)+1-u)*g j k := by
    rw [diag]; ring
  have each (j : Fin q) (k : Fin d) :
      ((j.val:ℂ)-k.val)*f j k + ((j.val:ℂ)+1-k.val)*g j k=0 := by
    have H := hb (.inl k) j
    simp [rowX,rowZ,hs,mul_ite] at H
    rw [←rel]
    exact H
  have shared (j : Fin q) :
      ∑ k : Fin d, (((j.val:ℂ)-d)*f j k+((j.val:ℂ)+1-d)*g j k)=0 := by
    have H := hb (.inr 0) j
    simpa only [rowX,rowZ,hs,mul_one,rel] using H
  obtain ⟨hf,hg⟩ := eliminate hq hd f g edge each shared
  funext ⟨i,j,k⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact hf j k
  · exact hg j k
  · change h j k=0
    simp [diag,hf,hg]

#print axioms pencil_zero
end
end RectangularH3.Wide29.Chain
