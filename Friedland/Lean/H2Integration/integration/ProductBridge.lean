import CrossWords
import DirectTransfer
import ReuseHeadCoreFactorPort

section
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
open Matrix _root_.Friedland.Word.Multiplication _root_.Friedland.Word.Multiplication.Direct
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000
variable {q a h k : ℕ}

theorem packed_cross (D : Data) (d : ℕ → ℕ) (b c : Fin q)
    (hd : ∀ i : Fin (q*a*(a+2*(h+2))),D.pure[i.val]?.getD 0=(d i : ℤ))
    (r j : Fin (nx a)) :
    crossMatrix (a:=a) (h:=h) (k:=k) D b c r j =
      (packedEntry d a h b c r j : ℤ) := by
  have aux (u : Fin q) (t : Fin a) (p : ℕ) (hp : p < a+2*(h+2)) :
      read D.pure (a+2*(h+2)) (u.val*a+t.val) p =
        (d ((u.val*a+t.val)*(a+2*(h+2))+p) : ℤ) := by
    have h1 := Nat.mul_le_mul_right a (Nat.succ_le_of_lt u.isLt)
    rw [Nat.succ_mul] at h1
    have h2 : u.val*a+t.val+1≤q*a := by omega
    have h3 := Nat.mul_le_mul_right (a+2*(h+2)) h2
    rw [Nat.succ_mul] at h3
    exact hd ⟨_,by omega⟩
  obtain ⟨⟨t,p⟩,rfl⟩ := (xeCode (a:=a)).surjective r
  obtain ⟨⟨m,x,y⟩,rfl⟩ := (xrCode (a:=a)).surjective j
  have ej : (xrCode (m,x,y)).val = y.val+2*x.val+4*m.val := rfl
  have jmod : (y.val+2*x.val+4*m.val)%4/2=x.val := by omega
  have jbit : (y.val+2*x.val+4*m.val)%2=y.val := by omega
  have jdiv : (y.val+2*x.val+4*m.val)/4=m.val := by omega
  unfold crossMatrix crossAt
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases p with
  | inl p =>
    have er : (xeCode (t,Sum.inl p)).val=p.val+4*t.val := rfl
    have eq : (p.val+4*t.val)%4=p.val := by omega
    have eq' : (p.val+4*t.val)/4=t.val := by omega
    simp only [crossEq,entry,Sum.inl.injEq,Prod.mk.injEq,true_and,Y,X,
      if_true,packedEntry,er,ej,eq,eq',jmod,jbit,jdiv,p.isLt,Fin.ext_iff]
    rw [aux b t m (by omega),aux b t (a+x.val) (by omega)]
    split_ifs <;> simp_all only [Nat.cast_mul,Nat.cast_zero,Nat.add_assoc]
  | inr p =>
    have er : (xeCode (t,Sum.inr p)).val=2+p.val+4*t.val := rfl
    have eq : (2+p.val+4*t.val)%4=2+p.val := by omega
    have eq' : (2+p.val+4*t.val)/4=t.val := by omega
    have hn : ¬ 2+p.val<2 := by omega
    have hm : 2+p.val-2=p.val := by omega
    simp only [crossEq,entry,Sum.inl.injEq,Prod.mk.injEq,true_and,Z,X,
      if_true,packedEntry,er,ej,eq,eq',jmod,jbit,jdiv,hn,if_false,hm,Fin.ext_iff]
    rw [aux c t m (by omega),aux c t (a+h+2+y.val) (by omega)]
    split_ifs <;> simp_all only [Nat.cast_mul,Nat.cast_zero,Nat.add_assoc]

theorem packed_unit (D : Data) (d : ℕ → ℕ) (b c : Fin q)
    (hd : ∀ i : Fin (q*a*(a+2*(h+2))),D.pure[i.val]?.getD 0=(d i : ℤ))
    (hn : a*4≤2048) (v : ℕ → ℕ)
    (hcheck : ∀ i : Fin (a*4),fastTest d a h b c i v = true) :
    IsUnit ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ)) := by
  refine DirectTransfer.unit _ hn (fun i => v i) ?_
  intro i
  refine fastTest_sound d a h b c v _ ?_ i (hcheck i)
  intro r j
  change (Int.castRingHom F) (crossMatrix (a:=a) (h:=h) (k:=k) D b c r j) = _
  refine (congrArg (Int.castRingHom F) (packed_cross (k:=k) (a:=a) (h:=h) D d b c hd r j)).trans ?_
  change (((packedEntry d a h b c r j : ℕ) : ℤ) : F) = _
  simp
#print axioms packed_unit
end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort

end

section
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
open Matrix HeadCoreFiniteKernel
noncomputable section
set_option maxHeartbeats 2400000
variable {q b c l s r : ℕ}
local notation "F" => ZMod 1009

def border (A : Matrix (Fin l) (Fin (b+c)) F) : Matrix (Fin l) (Fin b) F :=
  A.submatrix id (fun j => finSumFinEquiv (Sum.inl j : Fin b ⊕ Fin c))
def center (A : Matrix (Fin l) (Fin (b+c)) F) : Matrix (Fin l) (Fin c) F :=
  A.submatrix id (fun j => finSumFinEquiv (Sum.inr j : Fin b ⊕ Fin c))

theorem split_mul (A : Matrix (Fin l) (Fin (b+c)) F) (v : Fin c → F) (z : Fin b → F) :
    A *ᵥ localVec v z = border A *ᵥ z + center A *ᵥ v := by
  funext i
  simp only [mulVec,dotProduct,Pi.add_apply]
  rw [← (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).sum_comp,Fintype.sum_sum_type]
  simp [border,center,localVec]

def reduced (C : Matrix (Fin s) (Fin c) F) (R : Fin q → Matrix (Fin r) (Fin c) F) :
    Matrix (Fin s ⊕ Fin q × Fin r) (Fin c) F :=
  fun i => Sum.elim C (fun p => R p.1 p.2) i

/-- Each local matrix is tested by a left inverse on its border and a
set of combinations killing the border. No comparison with a particular
Gaussian elimination trace is needed. -/
theorem local_by_products
    (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin q → Matrix (Fin l) (Fin (b+c)) ℤ)
    (U : Fin q → Matrix (Fin b) (Fin l) F)
    (V : Fin q → Matrix (Fin r) (Fin l) F)
    (R : Fin q → Matrix (Fin r) (Fin c) F)
    (Z : Matrix (Fin c) (Fin s ⊕ Fin q × Fin r) F)
    (hu : ∀ i,U i * border (b:=b) (c:=c) (modM (A i)) = 1)
    (hv : ∀ i,V i * border (b:=b) (c:=c) (modM (A i)) = 0)
    (hr : ∀ i,V i * center (b:=b) (c:=c) (modM (A i)) = R i)
    (hz : Z * reduced (modM C) R = 1)
    (v : Fin c → F) (z : Fin q → Fin b → F)
    (hc : (modM C).mulVec v=0)
    (ha : ∀ i,(modM (A i)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  have hA (i : Fin q) := ha i
  simp only [split_mul] at hA
  have hR (i : Fin q) : R i *ᵥ v=0 := by
    have h := congrArg (V i).mulVec (hA i)
    rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,hv,hr,zero_mulVec,zero_add,mulVec_zero] at h
    exact h
  have he : reduced (modM C) R *ᵥ v=0 := by
    funext i
    rcases i with i|⟨i,j⟩
    · exact congrFun hc i
    · exact congrFun (hR i) j
  have hzero := congrArg Z.mulVec he
  rw [mulVec_mulVec,hz,one_mulVec,mulVec_zero] at hzero
  refine ⟨hzero,fun i => ?_⟩
  have h := congrArg (U i).mulVec (hA i)
  rw [hzero,mulVec_zero,add_zero,mulVec_mulVec,hu,one_mulVec,mulVec_zero] at h
  exact h
#print axioms local_by_products
end
end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort

end
