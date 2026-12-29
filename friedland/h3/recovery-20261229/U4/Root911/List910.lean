import Joined909
import Root903
namespace RectangularH3.Upper.Ridge.Fine
open Move Link CrossRange Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 156000
variable {a b c : ℕ}
def list910 : List (ℕ×ℕ×ℕ) := [(48,49,191),(48,50,199),(48,50,196),(48,53,210),(50,51,184),(48,54,187),(51,51,188),(48,55,192),(49,54,192),(51,52,192),(48,56,195),(50,54,197),(51,53,198),(48,57,200),(51,54,200),(48,58,205),(48,58,203),(49,57,204),(51,55,206),(51,55,204),(52,54,207),(52,54,205),(48,59,208),(48,59,206),(50,57,209),(50,57,208),(51,56,209),(51,56,208),(53,54,209),(48,60,211),(52,58,222),(55,55,223)]

def short910 (x:ℕ×ℕ×ℕ) : Bool :=
  let a:=x.1
  let b:=x.2.1
  let c:=x.2.2
  let r:=expected a b c
  let l:=L a b
  let e:=deficit a b c
  let k:=r/c
  let v:=r-c*k
  let y:=e-k*l
  decide (a≤55 ∧ b≤60 ∧ c≤223 ∧ l≤108 ∧ e+72<10*l ∧
    8≤k ∧ k≤9 ∧ 0<v ∧ 2*v≤c ∧ k*l<e ∧ y+k*(k+1)<l ∧
    (y%2=1 ∨ l%2=1) ∧ v*l<c*y+v*(l-(y+k*(k+1))))
theorem exact910 : list910.length=32 ∧ list910.Nodup ∧
    (list910.filter (fun x=>tag893 x==8)).length=4 ∧
    (list910.filter (fun x=>tag893 x==9)).length=28 ∧
    list910.all short910=true := by decide +kernel
theorem split910 : (hits909 ++ list910).Nodup ∧ hits909.length=16 ∧
    (hits909 ++ list910).all (fun x=>decide (x∈list902))=true ∧
    list902.all (fun x=>decide (x∈hits909 ∨ x∈list910))=true := by decide +kernel
theorem old910 (h:(a,b,c)∈list910) : (a,b,c)∈list902 :=
  of_decide_eq_true (List.all_eq_true.mp split910.2.2.1 _ (List.mem_append_right _ h))
theorem keep910 (h:(a,b,c)∈list902) (bad:¬GridSpan a b c (expected a b c)) :
    (a,b,c)∈list910 := by
  have p:=List.all_eq_true.mp split910.2.2.2 (a,b,c) h
  simp only [decide_eq_true_eq] at p
  exact p.resolve_left (fun z=>bad (all909 _ z))
theorem bounds910 (h:(a,b,c)∈list910) :
    a≤55 ∧ b≤60 ∧ c≤223 ∧ L a b≤108 ∧ deficit a b c+72<10*L a b := by
  have v:=List.all_eq_true.mp exact910.2.2.2.2 (a,b,c) h
  simp only [short910,decide_eq_true_eq] at v
  exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1⟩
#print axioms exact910
#print axioms split910
#print axioms keep910
#print axioms bounds910
end RectangularH3.Upper.Ridge.Fine
