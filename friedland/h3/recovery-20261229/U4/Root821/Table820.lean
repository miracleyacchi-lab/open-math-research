import Book11J2
import Page814
import Book13J2
import Book13J3
import Book14J2
import Book14J3
import Book15J2
import Book15J3
namespace RectangularH3.Upper.Ridge.Fine.Mini
set_option Elab.async false
set_option maxRecDepth 150000
theorem join820 {p q:Bool} (hp:p=true) (hq:q=true) : (p && q)=true:=by rw [hp,hq];rfl
theorem merge820 (s d v w:Nat) (h:max 48 (3*s+1)=d) (f:s+2=v) (g:s+3=w)
  (one:search812 36 s v d (cut s - 1) d (cut s - 1)=true)
  (two:search812 36 s w d (cut s - 1) d (cut s - 1)=true) :
  book812 s=true := by
  dsimp only [book812]
  rw [h,f,g,one,two]
  rfl
theorem checked820 {s:Nat} (hs : 11≤s) (ht : s≤15) : book812 s=true := by
  have d:s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15:=by omega
  rcases d with rfl|rfl|rfl|rfl|rfl
  · exact partBook11J2
  · exact page814
  · exact merge820 13 48 15 16 rfl rfl rfl partBook13J2 partBook13J3
  · exact merge820 14 48 16 17 rfl rfl rfl partBook14J2 partBook14J3
  exact merge820 15 48 17 18 rfl rfl rfl partBook15J2 partBook15J3
#print axioms checked820
end RectangularH3.Upper.Ridge.Fine.Mini
