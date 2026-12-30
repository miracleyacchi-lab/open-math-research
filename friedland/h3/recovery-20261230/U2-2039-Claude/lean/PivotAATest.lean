import PivotAACost
open RectangularH3 RectangularH3.Reduction980
namespace RectangularH3.SmallW.Raw.Pivot
open Layout ApplyZ MediumAA
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 125000
variable {b c d E r h:ℕ}

def model : Schema := ⟨5,6,0,(8,18),[(1,1),(3,5),(2,3)]⟩
def Checks : Prop := ∀q∈queries model,Verified q

theorem lower (ok:Checks) (sum:r+E=5*b) (eq:E=b+3+d) (lo:7≤d) (hb:8≤b)
    (high:3*d≤2*b+5) : SmallVTestI 5 b r h 6 (b+3) E:=by
  obtain ⟨xs,p,w,t⟩:=Layout.row2 (P:=allowed45 3 2) (m:=3) (t:=d-7) (B:=b-8)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr ⟨rfl,rfl⟩)) (by omega)
  have mem:∀ x∈xs,x∈model.types:=by
    intro x hx
    rcases p x hx with rfl|rfl|⟨_,rfl⟩ <;> decide
  have bound:∀x∈((8,18)::xs), x.2≤5*x.1:=by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · decide
    rcases p x hx with rfl|rfl|⟨_,rfl⟩ <;> decide
  have cols:width ((8,18)::xs)=b:=by change 8+width xs=b;omega
  have outs:height ((8,18)::xs)=E:=by change 18+height xs=E;omega
  have pts:=sumPoints 5 bound
  rw [cols,outs] at pts
  have a:Allocation 5 b r E 6 (8,18) xs:=
    ⟨by rw [lengthLabels];exact cols,by rw [lengthLabels];exact outs,by omega,by decide⟩
  have line:b+3+2=5+b:=by omega
  apply (pack (by decide) line a).applyTests sum
  intro i j
  rw [packQuery]
  exact ok _ (complete mem _ _)

theorem upper (ok:StarAA) (sum:r+E=5*b) (eq:E=b+3+d) (hb:18≤b)
    (lo:b+14≤2*d) (hi:5*d≤4*b+8) : SmallVTestI 5 b r h 6 (b+3) E:=by
  obtain ⟨xs,p,w,t⟩:=Layout.star (B:=b-18) (t:=d-16) (by omega) (by omega)
  have fit:Matches 5 6 b E (18,37) xs:=
    ⟨by dsimp;omega,by dsimp;omega,.inr ⟨rfl,rfl,rfl,p⟩⟩
  have mem:∀ x∈xs,x∈starSpec.types:=fun x hx=>four46 x (p x hx)
  exact byShape (by decide) (by omega) sum fit (fun i j=>ok _ (complete mem i j))

def available (b d:ℕ):Prop:=
  18≤b ∧ 7≤d ∧ 5*d≤4*b+8 ∧ (3*d≤2*b+5 ∨ b+14≤2*d) ∧ (Fee 5 b d 6 ∨ price6 b d=true)
instance (b d:ℕ):Decidable (available b d):=by unfold available;infer_instance

theorem grid (ok:Checks) (star:StarAA) (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (use:available b d) : GridSpan 5 b c (expected 5 b c):=by
  have line:L 5 b=b+3:=by unfold L;omega
  obtain ⟨sum,cost⟩:=volume st eq
  have cr:c≤expected 5 b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L 5 b by omega)
    exact (Nat.mul_le_mul_left c (show L 5 b≤deficit 5 b c by omega)).trans cost
  obtain ⟨hb,hd,hi,side,pay⟩:=use
  have t:SmallVTestI 5 b (expected 5 b c) (expected 5 b c-c) 6 (b+3) (deficit 5 b c):=by
    rcases side with s|s
    · exact lower ok sum (by omega) hd (by omega) s
    exact upper star sum (by omega) hb s hi
  rcases pay with q|q
  · obtain ⟨er,u,v⟩:=(iffPrice (n:=3) st eq).mp q
    rw [←line] at t
    exact smallV720I (h:=expected 5 b c-c) (by omega) (by omega) (by omega) sum
      (by omega) eq (by omega) (by omega) er cost u v t
  have := st.ordered₂
  rw [line] at cost
  exact exactGrid (by omega) (by omega) (by omega) sum cost q t

#print axioms grid
end RectangularH3.SmallW.Raw.Pivot
