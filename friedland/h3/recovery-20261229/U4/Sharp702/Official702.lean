import Table701
namespace RectangularH3.Backwards107.YearEnd
end RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 140000

def hasPlan702 (a b c j : ℕ) : Prop :=
  2*L a b≤deficit a b c ∧ 2≤j ∧ j+1<a ∧ 2*(j+1)-3+j≤L a b ∧
  deficit a b c+(j+2)≤expected a b c ∧
  (∃ q : Fin b→ℕ, (∑ i,q i)=deficit a b c+(j+1) ∧ (∀ i,0<q i) ∧ Plan a b j q) ∧
  pay700 (L a b) (deficit a b c) c j ∧
  short674 (L a b) (deficit a b c) c (expected a b c) (j+1)

theorem plan702 {a b c j : ℕ} (ready : ready679 a b c j)
    (small : short674 (L a b) (deficit a b c) c (expected a b c) (j+1)) :
    hasPlan702 a b c j := by
  obtain ⟨_,_,_,big,_,_,room,ticket,test⟩:=ready
  unfold test678 at test
  dsimp only at test
  obtain ⟨lt,droom,mass,hb,ha,hc,h98,_⟩:=test
  have len := Nat.le_of_mul_le_mul_left droom (by omega)
  rw [Nat.add_sub_cancel] at hb hc
  exact ⟨by omega,ticket.1,ticket.2.1,by omega,room,spend654 ticket,⟨mass,hb,ha,hc,h98⟩,small⟩

theorem realize702 {a b c j : ℕ} (ha : 48≤a) (ab : a≤b) (lo : L a b+5≤c)
    (h : hasPlan702 a b c j) : GridSpan a b c (expected a b c) := by
  obtain ⟨big,hj,ka,len,room,fit,pay,small⟩ := h
  exact plan700 (by omega) ab lo big hj ka len room fit pay small

def final702 (P : Scope) : Scope := fun a b c => final668 P a b c ∧ ¬∃j, hasPlan702 a b c j

theorem omit702 (P : Scope) (x : Record655) (hx:x∈Table680.table) :
    ¬ final702 P x.a x.b x.c :=
  fun h=> h.2 ⟨x.j,plan702 (Table680.checked x hx) (short682 x hx)⟩

theorem reduced702 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final702 P) := by
  refine (actualReduced668 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_cases done : ∃j,hasPlan702 a b c j
  · obtain ⟨j,hj⟩:=done
    exact realize702 ha st.ordered₁ lo hj
  exact w st ⟨⟨p.1,done⟩,p.2⟩ lo gap ha nh hard

#print axioms omit702
#print axioms reduced702
end RectangularH3.Upper.Ridge
