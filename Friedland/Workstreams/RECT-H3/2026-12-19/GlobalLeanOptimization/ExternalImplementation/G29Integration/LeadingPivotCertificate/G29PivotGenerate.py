from pathlib import Path
src=Path(__file__).with_name('gen_uq.py').read_text()
prefix=src.split(' start,stop=')[0]
ns={}
exec(prefix,ns)
U=ns['U'];k=ns['k']
print('import Mathlib.Data.Nat.Basic')
print('namespace RectangularH3.External.G29')
print('set_option maxRecDepth 22000\nset_option maxHeartbeats 6000000')
print(f'def pivotDiag{k} : List Nat := ['+','.join(str(int(U[i,i])) for i in range(1103))+']')
print(f'''private theorem pivotDiag{k}_checked :
    pivotDiag{k}.all (fun x => decide (0 < x ∧ x < 1009)) = true := by decide +kernel
private theorem pivotDiag{k}_size : pivotDiag{k}.length = 1103 := rfl
theorem pivotDiag{k}_bounds (i : Fin 1103) :
    0 < pivotDiag{k}[i.val]! ∧ pivotDiag{k}[i.val]! < 1009 := by
  have hi : i.val < pivotDiag{k}.length := pivotDiag{k}_size.symm ▸ i.isLt
  rw [getElem!_pos (pivotDiag{k}) i.val hi]
  exact of_decide_eq_true (List.all_eq_true.mp pivotDiag{k}_checked _ (List.getElem_mem hi))
#print axioms pivotDiag{k}_bounds''')
print('end RectangularH3.External.G29')
