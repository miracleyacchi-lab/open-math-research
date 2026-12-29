import Aspect735
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 140000
variable {a b c : ℕ}

def box736 (a b c : ℕ) : Prop :=
  let l:=L a b
  let e:=deficit a b c
  let s:=e/l
  8*l<e ∧ a<21*(s+1) ∧ s*(s-1)≤l+12 ∧ c<23*l ∧
    (2*l≤c+5 → b<4*((s+5)*(s+5))) ∧
    (c≤2*l → a≤134 ∨ 9*a<b)

theorem pin736 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:8*L a b<deficit a b c) (miss:¬ GridSpan a b c (expected a b c)) : box736 a b c := by
  let s:=deficit a b c/L a b
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  have hs:8≤s:=(Nat.le_div_iff_mul_le lp).mpr big.le
  have lo : s*L a b≤deficit a b c:=Nat.div_mul_le_self _ _
  have hi : deficit a b c<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  have da:a<21*(s+1):=lt_of_not_ge (fun h=>miss (aspect735 st edge big h))
  have small:¬Broad331.reached a b c:=fun h=>miss (Broad331.reachedGrid ha ab (by omega) h)
  refine ⟨big,da,?_,?_,?_,?_⟩
  · have q:s≤expected a b c/c:=by
      apply (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr
      apply Nat.le_of_mul_le_mul_right _ lp
      nlinarith only [Nat.mul_le_mul_left c lo,price]
    have u:=Nat.mul_le_mul q (Nat.sub_le_sub_right q 1)
    have v:¬Broad331.enough a b c:=fun h=>small (.inl h)
    unfold Broad331.enough at v
    change s*(s-1)≤L a b+12
    omega
  · by_contra! h
    have v:=Nat.mul_le_mul h lo
    have low:24*s*L a b≤a*b:=by
      apply Nat.le_of_mul_le_mul_right _ lp
      nlinarith only [v,price,Nat.mul_le_mul_right (L a b) lo,congrArg (fun t=>t*L a b) eq]
    exact absurd low (not_le_of_gt (Nat.mul_lt_mul_of_lt_of_le (by omega : a<24*s) (by omega : b≤L a b) (by omega)))
  · intro ge
    by_contra! bad
    have ix:(deficit a b c+6)/L a b<s+2:=(Nat.div_lt_iff_lt_mul lp).mpr
      (by nlinarith only [hi,show 6≤L a b by omega])
    have wd:4*(((deficit a b c+6)/L a b+4)*((deficit a b c+6)/L a b+4))≤b:=
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega : _≤s+5) (by omega : _≤s+5))).trans bad
    exact miss (actualHighGrid668 a b c st ha (by omega) (by omega)
      (.inr (.inr (.inr (.inr (.inr ⟨by omega,wd⟩)))))
      )
  · intro ge
    by_contra! bad
    exact small (.inr ⟨ge,.inr ⟨by omega,by omega⟩⟩)

def only736 (P : Scope) : Scope := fun a b c => P a b c ∧ box736 a b c
theorem reduced736 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (only736 P) := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w
  apply (reduced731 P).mpr
  intro a b c st p lo gap ha nh hard
  by_contra bad
  exact bad (w st ⟨⟨retains731 P p.1,pin736 st ha lo p.1.2 bad⟩,p.2⟩ lo gap ha nh hard)

theorem official736 : RootPortFourth198 (fun a b c => ¬box736 a b c) := by
  apply (reduced736 _).mpr
  intro a b c _ p
  exact (p.1.1 p.1.2).elim
#print axioms pin736
#print axioms reduced736
#print axioms official736
end RectangularH3.Upper.Ridge
