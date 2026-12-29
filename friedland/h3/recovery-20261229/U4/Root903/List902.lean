import Root894
import New897
import New899
import Direct901
namespace RectangularH3.Upper.Ridge.Fine
open Move Link CrossRange Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 390000000
set_option maxRecDepth 170000
variable {a b c : ℕ}
def list902 : List (ℕ×ℕ×ℕ) := [(48,49,191),(48,50,199),(48,50,196),(48,53,210),(48,48,184),(49,49,172),(49,49,171),(48,52,179),(50,50,182),(50,51,184),(48,54,187),(51,51,188),(48,55,192),(48,55,186),(49,54,192),(51,52,219),(51,52,192),(48,56,195),(50,54,197),(51,53,198),(48,57,200),(51,54,200),(52,53,198),(48,58,205),(48,58,203),(49,57,204),(51,55,206),(51,55,204),(52,54,207),(52,54,205),(48,59,208),(48,59,206),(50,57,209),(50,57,208),(51,56,209),(51,56,208),(53,54,209),(48,60,211),(54,54,211),(52,58,222),(55,55,223),(55,55,221),(55,56,226),(56,57,236),(56,57,235),(54,57,196),(49,67,214),(57,59,222)]

def good902 (x : ℕ×ℕ×ℕ) : Bool :=
  let a:=x.1
  let b:=x.2.1
  let c:=x.2.2
  decide (48≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ a≤57 ∧ b≤67 ∧ c≤236 ∧ L a b≤114 ∧
    8*L a b<deficit a b c ∧ deficit a b c+72<11*L a b)
theorem exact902 : list902.length=48 ∧ list902.Nodup ∧
    (list902.filter (fun x=>tag893 x==8)).length=4 ∧
    (list902.filter (fun x=>tag893 x==9)).length=41 ∧
    (list902.filter (fun x=>tag893 x==10)).length=3 ∧
    list902.all good902=true := by decide +kernel
theorem bounds902 (mem:(a,b,c)∈list902) :
    48≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ a≤57 ∧ b≤67 ∧ c≤236 ∧ L a b≤114 ∧
    8*L a b<deficit a b c ∧ deficit a b c+72<11*L a b := by
  have z:=List.all_eq_true.mp exact902.2.2.2.2.2 (a,b,c) mem
  simpa only [good902,decide_eq_true_eq] using z
theorem smaller902 : left893.all (fun x=>decide (x∈list902 ∨ x∈hits897 ∨ x∈hits899 ∨ x∈hits901))=true := by
  decide +kernel
theorem keep902 (mem:(a,b,c)∈left893) (bad:¬GridSpan a b c (expected a b c)) :
    (a,b,c)∈list902 := by
  have p:=List.all_eq_true.mp smaller902 (a,b,c) mem
  simp only [decide_eq_true_eq] at p
  rcases p with p|p|p|p
  · exact p
  · exact (bad (all897 _ p)).elim
  · exact (bad (all899 _ p)).elim
  · exact (bad (all901 _ p)).elim

theorem fullPartition902 : hits897.length=35 ∧ hits899.length=29 ∧ hits901.length=12 ∧
    (hits897 ++ hits899 ++ hits901 ++ list902).Nodup ∧
    (hits897 ++ hits899 ++ hits901 ++ list902).all (fun x=>decide (x∈left893))=true := by
  decide +kernel
#print axioms fullPartition902
#print axioms exact902
#print axioms bounds902
#print axioms keep902
end RectangularH3.Upper.Ridge.Fine
