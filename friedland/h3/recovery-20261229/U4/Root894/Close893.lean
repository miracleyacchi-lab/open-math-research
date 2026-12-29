import Map871
import Entries885
import Far887
import Settle874
import Extra892
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange YearEnd
set_option Elab.async false
set_option maxHeartbeats 580000000
set_option maxRecDepth 165000
variable {a b c s l : ℕ}

def left893 : List (ℕ×ℕ×ℕ) := [(48,49,191),(48,50,199),(48,50,196),(48,53,210),(48,48,184),(48,49,171),(48,49,163),(48,50,193),(48,50,166),(49,49,193),(49,49,172),(49,49,171),(49,49,168),(48,51,171),(49,50,173),(49,50,170),(48,52,179),(49,51,175),(49,51,172),(50,50,204),(50,50,182),(50,50,175),(48,53,182),(49,52,180),(50,51,184),(50,51,179),(48,54,187),(48,54,185),(48,54,182),(49,53,186),(50,52,186),(50,52,184),(51,51,188),(51,51,186),(51,51,183),(48,55,192),(48,55,191),(48,55,190),(48,55,186),(49,54,192),(50,53,188),(51,52,219),(51,52,193),(51,52,192),(51,52,187),(48,56,196),(48,56,195),(48,56,194),(50,54,197),(50,54,196),(50,54,193),(51,53,198),(51,53,197),(51,53,194),(52,52,191),(48,57,200),(48,57,197),(49,56,197),(49,56,195),(50,55,198),(51,54,200),(51,54,199),(51,54,198),(52,53,198),(52,53,197),(48,58,205),(48,58,203),(48,58,202),(48,58,201),(49,57,204),(49,57,203),(51,55,206),(51,55,205),(51,55,204),(52,54,207),(52,54,205),(52,54,203),(48,59,208),(48,59,207),(48,59,206),(50,57,209),(50,57,208),(50,57,206),(51,56,209),(51,56,208),(51,56,206),(53,54,209),(53,54,208),(48,60,211),(54,54,211),(54,54,209),(52,58,222),(55,55,223),(55,55,221),(55,56,226),(56,57,236),(56,57,235),(50,53,171),(48,56,173),(48,56,167),(52,54,177),(53,53,181),(51,57,190),(48,61,188),(48,61,186),(51,58,189),(53,56,190),(52,58,195),(54,56,193),(49,62,195),(52,59,198),(54,57,196),(53,60,205),(55,58,206),(49,67,214),(53,63,219),(57,59,222),(58,58,218),(56,61,226),(55,63,229),(56,62,230),(57,61,229),(59,59,230),(53,66,231)]
def ok893 (x:ℕ×ℕ×ℕ) : Bool :=
  decide (x∈left893 ∨ x∈seven874 ∨ x∈hits885 ∨ x∈hits887 ∨ x∈hits892)
def tag893 (x:ℕ×ℕ×ℕ) : ℕ := (deficit x.1 x.2.1 x.2.2+72)/L x.1 x.2.1
def zone893 (x:ℕ×ℕ×ℕ) : Bool :=
  decide (deficit x.1 x.2.1 x.2.2+72<11*L x.1 x.2.1 ∧ L x.1 x.2.1≤117 ∧
    x.1≤59 ∧ x.2.1≤67 ∧ x.2.2≤236)
theorem count893 : left893.length=124 ∧ left893.Nodup ∧
    (left893.filter (fun x=>tag893 x==8)).length=4 ∧
    (left893.filter (fun x=>tag893 x==9)).length=93 ∧
    (left893.filter (fun x=>tag893 x==10)).length=27 := by decide +kernel
theorem small893 : left893.all zone893=true := by decide +kernel
theorem shape893 (h:(a,b,c)∈left893) :
    deficit a b c+72<11*L a b ∧ L a b≤117 ∧ a≤59 ∧ b≤67 ∧ c≤236 := by
  have z:=List.all_eq_true.mp small893 (a,b,c) h
  simpa only [zone893,decide_eq_true_eq] using z
theorem sieve893 : (List.range 4).all (fun i=>(List.range 43).all
    (fun n=>(Mini.Pool.keep (8+i) (94+n)).all ok893))=true := by decide +kernel
theorem trim893 (hs:8≤s) (ht:s≤11) (lp:94≤l) (lt:l≤136)
    (bad:¬GridSpan a b c (expected a b c))
    (live:(a,b,c)∈Mini.Pool.keep s l) : (a,b,c)∈left893 := by
  have u:=List.all_eq_true.mp sieve893 (s-8) (List.mem_range.mpr (by omega))
  have k:=List.all_eq_true.mp u (l-94) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hs,Nat.add_sub_of_le lp] at k
  have p:=List.all_eq_true.mp k (a,b,c) live
  simp only [ok893,decide_eq_true_eq] at p
  rcases p with p|p|p|p|p
  · exact p
  · exact (bad (done874 _ p)).elim
  · exact (bad (all885 _ p)).elim
  · exact (bad (all887 _ p)).elim
  · exact (bad (all892 _ p)).elim
#print axioms count893
#print axioms shape893
#print axioms trim893
end RectangularH3.Upper.Ridge.Fine
