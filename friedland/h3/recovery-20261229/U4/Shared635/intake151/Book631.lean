import Pay630
namespace RectangularH3.Upper.Move
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 80000
set_option exponentiation.threshold 32000000

def tab (a b : ℕ) :=
  let l:=a+b-2
  let e:=51*l/10+1
  (List.range (6*l-30-e)).all (fun i=>decide (fuel a b (e+i) 7))
def line (a : ℕ) := (List.range (61-a)).all (fun i=>tab a (a+i))
theorem row48 : line 48=true := by decide +kernel
theorem row49 : line 49=true := by decide +kernel
theorem row50 : line 50=true := by decide +kernel
theorem row51 : line 51=true := by decide +kernel
theorem row52 : line 52=true := by decide +kernel
theorem row53 : line 53=true := by decide +kernel
theorem row54 : line 54=true := by decide +kernel
theorem row55 : line 55=true := by decide +kernel
theorem row56 : line 56=true := by decide +kernel
theorem row57 : line 57=true := by decide +kernel
theorem row58 : line 58=true := by decide +kernel
theorem row59 : line 59=true := by decide +kernel
theorem row60 : line 60=true := by decide +kernel

theorem all_rows (a : ℕ) (ha : 48≤a) (hb : a≤60) : line a=true := by
  have h : a=48 ∨ a=49 ∨ a=50 ∨ a=51 ∨ a=52 ∨ a=53 ∨ a=54 ∨ a=55 ∨ a=56 ∨ a=57 ∨ a=58 ∨ a=59 ∨ a=60 :=by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
theorem entry {a b E : ℕ} (ha : 48≤a) (ab : a≤b) (hb : b≤60)
    (lo : 51*L a b<10*E) (hi : E+30<6*L a b) : fuel a b E 7 := by
  have x:=all_rows a ha (by omega)
  have y:=List.all_eq_true.mp x (b-a) (List.mem_range.mpr (by omega))
  rw [show a+(b-a)=b by omega] at y
  let e:=51*(a+b-2)/10+1
  have ll : L a b=a+b-2:=rfl
  have le : e≤E:=by unfold e;omega
  have z:=List.all_eq_true.mp y (E-e) (List.mem_range.mpr (by change E-e<6*(a+b-2)-30-e;omega))
  change decide (fuel a b (e+(E-e)) 7)=true at z
  rw [show e+(E-e)=E by omega] at z
  exact of_decide_eq_true z
#print axioms entry
end RectangularH3.Upper.Move
