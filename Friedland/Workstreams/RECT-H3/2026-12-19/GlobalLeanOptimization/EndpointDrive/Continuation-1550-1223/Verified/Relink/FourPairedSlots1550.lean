import FourV24OddBudget1225
namespace RectangularH3.Four.V24
noncomputable section

/-- V24 §6.19: place δ repeated roots in q−1 left diagonal factors.
One coordinate of each pair is its prescribed distinct tail coordinate.
Pairs are disjoint within each factor, via a half-cycle translation. -/
theorem paired_left_slots1550 {l q δ:ℕ}
    (hl:2≤l) (_hq:2≤q) (hδ:δ≤l) (hCap:δ≤(l/2)*(q-1)) :
    ∃ (J K:Fin δ↪Fin l×Fin (q-1)),
      (∀s,(J s).1.val=l-δ+s.val) ∧
      (∀s,(J s).2=(K s).2) ∧ ∀s t,J s≠K t := by
  let h:=l/2
  have h0:0<h := by dsimp[h];omega
  have hh:2*h≤l := by dsimp[h];omega
  let j (s:Fin δ):Fin l:=⟨l-δ+s.val,by have:=s.isLt;omega⟩
  let k (s:Fin δ):Fin l:=⟨(j s).val+h-if l≤(j s).val+h then l else 0,by
    have hj: (j s).val<l := (j s).isLt
    split_ifs <;> omega⟩
  let g (s:Fin δ):Fin (q-1):=⟨s.val/h,by
    apply (Nat.div_lt_iff_lt_mul h0).mpr
    rw [mul_comm]
    exact lt_of_lt_of_le s.isLt hCap⟩
  have hJ:Function.Injective j := by
    intro s t he
    have hv:=congrArg Fin.val he
    change l-δ+s.val=l-δ+t.val at hv
    exact Fin.ext (by omega)
  have hK:Function.Injective k := by
    intro s t he
    have hv:=congrArg Fin.val he
    have hs: (j s).val<l := (j s).isLt
    have ht: (j t).val<l := (j t).isLt
    apply hJ
    apply Fin.ext
    change (j s).val+h-(if l≤(j s).val+h then l else 0) =
      (j t).val+h-(if l≤(j t).val+h then l else 0) at hv
    split_ifs at hv <;> omega
  refine ⟨⟨fun s=>(j s,g s),fun s t he=>hJ (congrArg Prod.fst he)⟩,
    ⟨fun s=>(k s,g s),fun s t he=>hK (congrArg Prod.fst he)⟩,fun _=>rfl,fun _=>rfl,?_⟩
  intro s t he
  have he1:=congrArg (fun v:Fin l×Fin (q-1)=>v.1.val) he
  have he2:=congrArg (fun v:Fin l×Fin (q-1)=>v.2.val) he
  change (j s).val=(j t).val+h-(if l≤(j t).val+h then l else 0) at he1
  change s.val/h=t.val/h at he2
  have hsmod:=Nat.mod_lt s.val h0
  have htmod:=Nat.mod_lt t.val h0
  have hs:=Nat.mod_add_div s.val h
  have ht:=Nat.mod_add_div t.val h
  rw [he2] at hs
  have hslt:s.val<t.val+h := by omega
  have htlt:t.val<s.val+h := by omega
  have hsJ: (j s).val=l-δ+s.val := rfl
  have htJ: (j t).val=l-δ+t.val := rfl
  rw [hsJ,htJ] at he1
  split_ifs at he1 <;> omega

#print axioms paired_left_slots1550
end
end RectangularH3.Four.V24
