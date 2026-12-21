from pathlib import Path
edges=[0,8,16,24,32,40,48,57]
ns='RectangularH3.D8Coordinate1522'
def head(*imports):
 return '\n'.join('import '+s for s in imports)+f'\nnamespace {ns}\nopen Matrix\nopen scoped BigOperators\nset_option maxRecDepth 30000\nset_option maxHeartbeats 6000000\n'
def write(name,s):Path(name+'.lean').write_text(s+f'\nend {ns}\n')
ids=[f'{lo}to{hi}' for lo,hi in zip(edges,edges[1:])]
h=head(*('D8CoordBlock'+id+'1522' for id in ids))
h+='open RectangularH3.Packet.G29Packed\n'
h+='theorem covered_rows1522 (P : Fin 57 → Prop)\n'
for lo,hi in zip(edges,edges[1:]): h+=f'    (h{lo} : ∀ i : Fin {hi-lo}, P (row{lo}to{hi} i))\n'
h+='    (i : Fin 57) : P i := by\n'
for lo,hi in zip(edges,edges[1:]):
 if hi<57: h+=f'  by_cases hh{hi} : i.val < {hi}\n  · '
 else: h+='  '
 h+=f'''let j : Fin {hi-lo} := ⟨i.val-{lo}, by have := i.isLt; omega⟩
{'    ' if hi<57 else '  '}have hj : row{lo}to{hi} j = i := Fin.ext (by dsimp [row{lo}to{hi},j]; omega)
{'    ' if hi<57 else '  '}exact hj ▸ h{lo} j
'''
h+='''attribute [local irreducible] physicalNat word u rhs quo physical
theorem words_all1522 : ∀ i : Fin 57, pack beta (List.ofFn (physicalNat i)) = word i :=
  covered_rows1522 (fun i => pack beta (List.ofFn (physicalNat i)) = word i) '''+' '.join('words'+id for id in ids)+'''
theorem norm_all1522 (i : Fin 57) (w : Fin 114) :
    (∑ k : Fin 57, (u i k : ZMod 1009) * physical k w) = (rhs i w : ZMod 1009) :=
  norm_handler1522 i words_all1522 (covered_rows1522 (fun j => (∑ k : Fin 57, u j k * word k) =
      pack beta (List.ofFn (rhs j)) + 1009 * pack beta (List.ofFn (quo j)))
    '''+' '.join('packed'+id for id in ids)+''' i) w
#print axioms words_all1522
#print axioms norm_all1522
'''
write('D8CoordNormAll1522',h)
h=head('D8CoordRoster1522')
h+='''def colEq : Fin 57 ⊕ Fin 57 ≃ Fin 114 := finSumFinEquiv
def nn (w : Fin 114) (f : Fin 57) : Nat :=
  (colEq.symm w).elim (fun i => topN i f) (fun g => if g=f then 1 else 0)
def reducedN (w : Fin 114) (f : Fin 57) : ZMod 1009 := (nn w f : ZMod 1009)
def fullN : Matrix (Fin 38 × Fin 13) (Fin 57) (ZMod 1009) :=
  fun c f => (e.symm c).elim (fun _ => 0) (fun w => reducedN w f)
def pick (f : Fin 57) : Fin 38 × Fin 13 := e (.inr (colEq (.inr f)))
theorem free_pick1522 (f g : Fin 57) : fullN (pick f) g = if f=g then 1 else 0 := by
  simp only [fullN,pick,Equiv.symm_apply_apply,Sum.elim_inr,reducedN,nn]
  split <;> rfl
theorem pivot_read1522 (i j : Fin 57) : reducedN (colEq (.inl i)) j = (topN i j : ZMod 1009) := by
  simp only [reducedN, nn, Equiv.symm_apply_apply, Sum.elim_inl]
theorem free_read1522 :
    Matrix.submatrix reducedN (fun f => colEq (.inr f)) id = 1 := by
  ext f g
  change reducedN (colEq (.inr f)) g = _
  simp only [reducedN, nn, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.one_apply]
  split <;> rfl
#print axioms free_pick1522
#print axioms free_read1522
'''
write('D8CoordFrame1522',h)
# Small, separately checked numeric row forms (3249 x 2 scalar outputs).
for lo,hi in zip(edges,edges[1:]):
 ident=f'{lo}to{hi}';m=hi-lo
 h=head('D8CoordFrame1522','D8CoordBlock'+ident+'1522')
 h+=f'''theorem pivot_formula{ident} :
    ∀ (i : Fin {m}) (q : Fin 57), rhs (row{ident} i) (colEq (.inl q)) =
      if row{ident} i=q then 1 else 0 := by decide +kernel
theorem free_formula{ident} :
    ∀ (i : Fin {m}) (q : Fin 57), rhs (row{ident} i) (colEq (.inr q)) =
      (1009 - topN (row{ident} i) q) % 1009 := by decide +kernel
#print axioms pivot_formula{ident}
#print axioms free_formula{ident}
'''
 write('D8CoordFormula'+ident+'1522',h)
h=head('D8CoordNormAll1522','BandNormalizedKernelBridge1200',*('D8CoordFormula'+id+'1522' for id in ids))
h+="attribute [local irreducible] colEq e rhs rawX rawY cell topN fullN reducedN actualX actualY\nprivate theorem pivot_all (i q : Fin 57) :\n    rhs i (colEq (.inl q)) = if i=q then 1 else 0 :=\n  covered_rows1522 (fun i => ∀ q : Fin 57, rhs i (colEq (.inl q)) = if i=q then 1 else 0) pivot_formula0to8 pivot_formula8to16 pivot_formula16to24 pivot_formula24to32 pivot_formula32to40 pivot_formula40to48 pivot_formula48to57 i q\nprivate theorem free_all (i q : Fin 57) :\n    rhs i (colEq (.inr q)) = (1009 - topN i q) % 1009 :=\n  covered_rows1522 (fun i => ∀ q : Fin 57, rhs i (colEq (.inr q)) = (1009 - topN i q) % 1009) free_formula0to8 free_formula8to16 free_formula16to24 free_formula24to32 free_formula32to40 free_formula40to48 free_formula48to57 i q\n\ndef L1522 : Matrix (Fin 57) (Fin 57) (ZMod 1009) := fun i j => (u i j : ZMod 1009)\ndef A1522 : Matrix (Fin 57) (Fin 114) (ZMod 1009) := physical\n\nprivate theorem castModNeg (n : Nat) (hn : n < 1009) :\n    (((1009 - n) % 1009 : Nat) : ZMod 1009) = -(n : ZMod 1009) := by\n  rw [ZMod.natCast_mod, Nat.cast_sub hn.le, show ((1009 : Nat) : ZMod 1009) = 0 by decide, zero_sub]\n\ntheorem coef_norm1522 (i : Fin 57) (w : Fin 114) :\n    (L1522 * A1522) i w = (rhs i w : ZMod 1009) :=\n  Eq.trans (Matrix.mul_apply (M:=L1522) (N:=A1522) (i:=i) (k:=w)) (norm_all1522 i w)\n\nprivate theorem resPivot1522 (i q : Fin 57) :\n    (rhs i (colEq (.inl q)) : ZMod 1009) =\n      (1 : Matrix (Fin 57) (Fin 57) (ZMod 1009)) i q := by\n  rw [pivot_all, Matrix.one_apply]\n  split <;> rfl\n\nprivate theorem resFree1522 (i q : Fin 57) :\n    (rhs i (colEq (.inr q)) : ZMod 1009) = -reducedN (colEq (.inl i)) q := by\n  rw [free_all, pivot_read1522]\n  exact castModNeg (topN i q) (by unfold topN; exact Nat.mod_lt _ (by decide))\n\ntheorem normalization_table1522 (i : Fin 57) (q : Fin 57 ⊕ Fin 57) :\n    (L1522 * A1522) i (colEq q) =\n      q.elim (fun f => (1 : Matrix (Fin 57) (Fin 57) (ZMod 1009)) i f)\n        (fun f => -reducedN (colEq (.inl i)) f) := by\n  cases q with\n  | inl t => exact (coef_norm1522 i (colEq (.inl t))).trans (resPivot1522 i t)\n  | inr t => exact (coef_norm1522 i (colEq (.inr t))).trans (resFree1522 i t)\n\nlocal instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩\ntheorem reduced_pair_kernel1522 (v : Fin 114 → ZMod 1009)\n    (hv : A1522.mulVec v = 0) :\n    reducedN.mulVec (fun f => v (colEq (.inr f))) = v :=\n  RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200\n    (K:=ZMod 1009) (I:=Fin 57) (P:=Fin 57) (F:=Fin 57) (C:=Fin 114)\n    A1522 reducedN L1522 colEq free_read1522 normalization_table1522 v hv\ntheorem actual_pair_kernel1522 (V : Fin 38 → Fin 13 → ZMod 1009)\n    (hv : RectangularH3.Gale.pairZero1422 actualX actualY V) :\n    ∃ z, ∀ j i, V j i = fullN.mulVec z (j,i) := by\n  have hv' : RectangularH3.Gale.pairZero1422 rawX rawY V := by\n    intro r\n    have h := hv (labelEquiv r)\n    simpa only [actualX,actualY,Equiv.symm_apply_apply] using h\n  let v (w : Fin 114) := V (cell w).1 (cell w).2\n  let z (f : Fin 57) := v (colEq (.inr f))\n  have h := reduced_pair_kernel1522 v (raw_pair_restriction1458 V hv')\n  unfold fullN\n  refine ⟨z, RectangularH3.Gale.extend_support_frame1458 e reducedN V\n    (raw_coordinate_zeros1458 V hv') z ?_⟩\n  intro w\n  exact (congrArg (fun q : Fin 38 × Fin 13 => V q.1 q.2) (retained_cell1458 w)).trans\n    (congrFun h w).symm\n#print axioms normalization_table1522\n#print axioms actual_pair_kernel1522\n\n"
write('D8CoordKernel1522',h.rstrip()+'\n')
