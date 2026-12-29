import Pages707A
import Pages707B
import Pages707C
import Pages707D
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 140000

theorem all707 (a : ℕ) (ha : 48≤a) (hb : a≤78) : line707 a=true := by
  rcases (show a=48 ∨ a=49 ∨ a=50 ∨ a=51 ∨ a=52 ∨ a=53 ∨ a=54 ∨ a=55 ∨ a=56 ∨ a=57 ∨ a=58 ∨ a=59 ∨ a=60 ∨ a=61 ∨ a=62 ∨ a=63 ∨ a=64 ∨ a=65 ∨ a=66 ∨ a=67 ∨ a=68 ∨ a=69 ∨ a=70 ∨ a=71 ∨ a=72 ∨ a=73 ∨ a=74 ∨ a=75 ∨ a=76 ∨ a=77 ∨ a=78 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact line48
  · exact line49
  · exact line50
  · exact line51
  · exact line52
  · exact line53
  · exact line54
  · exact line55
  · exact line56
  · exact line57
  · exact line58
  · exact line59
  · exact line60
  · exact line61
  · exact line62
  · exact line63
  · exact line64
  · exact line65
  · exact line66
  · exact line67
  · exact line68
  · exact line69
  · exact line70
  · exact line71
  · exact line72
  · exact line73
  · exact line74
  · exact line75
  · exact line76
  · exact line77
  · exact line78

theorem lookup707 {a b e : ℕ} (ha : 48≤a) (ab : a≤b) (hb : b≤78)
    (lo : 6*L a b<e) (hi : e≤7*L a b) :
    ticket654 a b e 8 ∨
    (ticket654 a b e 7 ∧ pay700 (L a b) e ((a*b-e)*L a b/e) 7) ∧
      screen705 (L a b) e ((a*b-e)*L a b/e) (a*b-e) 7 := by
  have x:=all707 a ha (by omega)
  have y:=List.all_eq_true.mp x (b-a) (List.mem_range.mpr (by omega))
  dsimp only at y
  rw [show a+(b-a)=b by omega] at y
  have z:=List.all_eq_true.mp y (e-(6*L a b+1)) (List.mem_range.mpr (by omega))
  rw [show 6*L a b+1+(e-(6*L a b+1))=e by omega] at z
  rcases Bool.or_eq_true_iff.mp z with h|h
  · exact .inl (of_decide_eq_true h)
  obtain ⟨t,g⟩:=Bool.and_eq_true_iff.mp h
  exact .inr ⟨of_decide_eq_true t,read705 g⟩
#print axioms lookup707
end RectangularH3.Upper.Ridge
