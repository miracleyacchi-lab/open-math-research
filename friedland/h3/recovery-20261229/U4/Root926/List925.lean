import Joined924
import Root911
namespace RectangularH3.Upper.Ridge.Fine
open Move Link CrossRange Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 158000
variable {a b c : ℕ}
def list925 : List (ℕ×ℕ×ℕ) := [(48,53,210),(50,57,209),(51,56,209),(53,54,209)]

def short925 (x:ℕ×ℕ×ℕ) : Bool :=
  let a:=x.1
  let b:=x.2.1
  let c:=x.2.2
  let r:=expected a b c
  let l:=L a b
  let e:=deficit a b c
  let k:=r/c
  let v:=r-c*k
  let y:=e-k*l
  decide (a≤53 ∧ b≤57 ∧ 209≤c ∧ c≤210 ∧ l%2=1 ∧ c*y≤v*l ∧ v*l<c*y+v)
theorem exact925 : list925.length=4 ∧ list925.Nodup ∧ list925.all short925=true := by decide +kernel
theorem split925 : (hits924 ++ list925).Nodup ∧ hits924.length=28 ∧
    (hits924 ++ list925).all (fun x=>decide (x∈list910))=true ∧
    list910.all (fun x=>decide (x∈hits924 ∨ x∈list925))=true := by decide +kernel
theorem old925 (h:(a,b,c)∈list925) : (a,b,c)∈list910 :=
  of_decide_eq_true (List.all_eq_true.mp split925.2.2.1 _ (List.mem_append_right _ h))
theorem keep925 (h:(a,b,c)∈list910) (bad:¬GridSpan a b c (expected a b c)) :
    (a,b,c)∈list925 := by
  have m:=List.all_eq_true.mp split925.2.2.2 (a,b,c) h
  simp only [decide_eq_true_eq] at m
  exact m.resolve_left (fun z=>bad (all924 _ z))
theorem bounds925 (h:(a,b,c)∈list925) :
    a≤53 ∧ b≤57 ∧ 209≤c ∧ c≤210 ∧ L a b%2=1 := by
  have v:=List.all_eq_true.mp exact925.2.2 (a,b,c) h
  simp only [short925,decide_eq_true_eq] at v
  exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1⟩
#print axioms exact925
#print axioms split925
#print axioms keep925
#print axioms bounds925
end RectangularH3.Upper.Ridge.Fine
