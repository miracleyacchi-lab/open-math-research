import U2Bare120
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
theorem fast126 (L1:l≤p) (L2:l≤q)
    (u1:p*(d+1)≤(p-3)*l) (u2:q*(e+1)≤(q-3)*l)
    (U V:Nat→Nat) (enough:x*l≤W+sumV U n+(p*(d+1)+q*(e+1)))
    (pay:∀t,t<n→U t≤V t*l):
    test p d q e l U V n x W=true:=by
  induction n generalizing x W with
  | zero=>
    rw [sumV] at enough
    have hb:x*l-W≤p*(d+1)+q*(e+1):=by omega
    rw [test]
    simp only [leaf,Bool.or_eq_true,decide_eq_true_eq]
    exact .inl (.inl (.inl (.inr ⟨L1,L2,u1,u2,hb⟩)))
  | succ n ih=>
    have un:=pay n (Nat.lt_succ_self n)
    have left:=fun t (h:t<n)=>pay t (by omega)
    rw [sumV] at enough
    rw [test]
    split
    · rfl
    split
    · rename_i no
      exact ih (by omega) left
    rw [Bool.and_eq_true]
    refine ⟨ih (by omega) left,ih ?_ left⟩
    rw [Nat.sub_mul]
    omega

theorem cover126 (hp:3*l≤p) (hl:d+2≤l):p*(d+1)≤(p-3)*l:=by
  have t:=Nat.mul_le_mul_left p hl
  rw [Nat.sub_mul]
  rw [show d+2=d+1+1 by omega,Nat.mul_add,Nat.mul_one] at t
  omega

theorem each126 (f:Nat→Bool) (hz:∀i,i<n→f i=true):allV f n=true:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [allV,Bool.and_eq_true]
    exact ⟨ih (fun i h=>hz i (by omega)),hz n (by omega)⟩

theorem split126 (u v:Nat→Nat):sumV (fun t=>u t+v t) n=sumV u n+sumV v n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumV,ih,sumV,sumV];omega

theorem mono126 {u v:Nat→Nat} (le:∀t,t<n→u t≤v t):sumV u n≤sumV v n:=by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    rw [sumV,sumV]
    exact Nat.add_le_add (ih fun t ht=>le t (by omega)) (le n (by omega))

theorem const126 (n v:Nat):sumV (fun _=>v) n=n*v:=by
  induction n with
  | zero=>simp [sumV]
  | succ n ih=>rw [sumV,ih,Nat.succ_mul]

theorem one126 (v:Nat) (hg:g<n):
    sumV (fun t=>if t=g then v else 0) n=v:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [sumV]
    split
    · rename_i eq
      have z:=mono126 (n:=n) (u:=fun t=>if t=g then v else 0) (v:=fun _=>0)
        (by intro t ht;rw [if_neg (show t≠g by omega)];omega)
      rw [const126,Nat.mul_zero] at z
      omega
    rw [ih (by omega),Nat.add_zero]

theorem factor126 (v:Nat) (u:Nat→Nat):
    sumV (fun t=>u t*v) n=sumV u n*v:=by
  induction n with
  | zero=>simp [sumV]
  | succ n ih=>rw [sumV,ih,sumV,Nat.add_mul]

#print axioms fast126
end RectangularH3.U2Jan.Num120
