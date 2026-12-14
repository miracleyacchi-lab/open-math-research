import MarkCell
import NumericSound
import SparseCore

/-! Bind the literal block checks to the selected rows and columns of the
original marked Jacobian. The row and column codes are equivalences. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
open _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8400
variable {a q h k n s:ℕ}

theorem cell_entry (seed:ℕ) (hn:0<n) (hk:k≤a) (hb:2*k*h<2^20)
    (r:Eqn a h k) (v:Slot a h) :
    LiteralParameterGlue.coreMatrix (input a q h k n seed hn hk) (ceCode r) (crCode v) =
      (cell seed r v:F) := by
  obtain ⟨hy,hz⟩:=addresses hb r v
  have ey:draw seed (r.1.val*h+v.2.1.val)=Jump.fast seed (r.1.val*h+v.2.1.val):=
    Jump.draw_eq lcg (fun _ => rfl) (fun _ _ => rfl) seed _ hy
  have ez:draw seed (k*h+r.1.val*h+v.2.2.val)=Jump.fast seed (k*h+r.1.val*h+v.2.2.val):=
    Jump.draw_eq lcg (fun _ => rfl) (fun _ _ => rfl) seed _ hz
  rcases r with ⟨t,i|j|l⟩ <;> rcases v with ⟨u,x,y⟩ <;> dsimp only at ey ez
  · by_cases hi:i=u <;> simp [LiteralParameterGlue.coreMatrix,coreAt,coreEq,LiteralParameterGlue.entry,
      Y,Z,input,mapData,factors,cell,hi,ey,ez,ZMod.natCast_mod]
  · by_cases hi:j=x <;> by_cases ht:u=t.castLE hk <;>
      simp [LiteralParameterGlue.coreMatrix,coreAt,coreEq,LiteralParameterGlue.entry,
        X,Z,input,mapData,factors,cell,hi,Fin.ext_iff,ey,ez] at *
  · by_cases hi:l=y <;> by_cases ht:u=t.castLE hk <;>
      simp [LiteralParameterGlue.coreMatrix,coreAt,coreEq,LiteralParameterGlue.entry,
        X,Y,input,mapData,factors,cell,hi,Fin.ext_iff,ey,ez] at *

theorem marked_inverse (seed:ℕ) (hn:0<n) (hk:k≤a) (hb:2*k*h<2^20)
    (r:Fin s→Eqn a h k) (v:Fin s→Slot a h)
    (A X:Array ℕ) (hs:s≤262144) (he:agree seed r v A)
    (hu:check s A X=true) :
    InvertibleRows ((LiteralParameterGlue.coreMatrix (input a q h k n seed hn hk)).submatrix
      (fun i => ceCode (r i)) (fun i => crCode (v i))) := by
  have hm:(LiteralParameterGlue.coreMatrix (input a q h k n seed hn hk)).submatrix
      (fun i => ceCode (r i)) (fun i => crCode (v i))=mat s A:=by
    ext i j
    rw [Matrix.submatrix_apply,cell_entry seed hn hk hb,he i j]
    rfl
  rw [hm]
  exact ⟨_,_,cert_rows s A X hs hu⟩

def rowLabel (r:Eqn a h k) : ℕ :=
  match r.2 with
  | .inl i => i.val
  | .inr _ => r.1.val

theorem entry_off (seed:ℕ) (r:Eqn a h k) (v:Slot a h)
    (hne:rowLabel r≠v.1.val) : cell seed r v=0 := by
  rcases r with ⟨t,i|j|l⟩ <;> rcases v with ⟨u,x,y⟩
  · change i.val≠u.val at hne
    exact if_neg (fun h => hne (congrArg Fin.val h))
  · change t.val≠u.val at hne
    exact if_neg (fun h => hne h.2.symm)
  · change t.val≠u.val at hne
    exact if_neg (fun h => hne h.2.symm)

theorem selected_diagonal (seed:ℕ) (hn:0<n) (hk:k≤a) (hb:2*k*h<2^20)
    (H:Fin a→ℕ) (r:∀ i,Fin (H i)→Eqn a h k) (v:∀ i,Fin (H i)→Slot a h)
    (hr:∀ i t,rowLabel (r i t)=i.val) (hv:∀ i t,(v i t).1=i)
    (A:Fin a→Array ℕ) (he:∀ i,agree seed (r i) (v i) (A i)) :
    (LiteralParameterGlue.coreMatrix (input a q h k n seed hn hk)).submatrix
      (fun u:Σ i,Fin (H i) => ceCode (r u.1 u.2))
      (fun u:Σ i,Fin (H i) => crCode (v u.1 u.2)) =
    Matrix.blockDiagonal' (fun i => mat (H i) (A i)) := by
  ext u w
  rcases u with ⟨i,t⟩
  rcases w with ⟨j,l⟩
  rw [Matrix.submatrix_apply,cell_entry seed hn hk hb]
  by_cases h:i=j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq,he i t l]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,entry_off,Nat.cast_zero]
    rw [hr,hv]
    exact fun e => h (Fin.ext e)

#print axioms entry_off
#print axioms selected_diagonal
#print axioms cell_entry
#print axioms marked_inverse
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
