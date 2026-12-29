import Split928
namespace RectangularH3.Join914.Odd
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas Shared155
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 96000
variable {a b c r s v p w n : ℕ}
def balance (a b r s p:ℕ):Prop:=
  let l:=a+b-2
  let y:=a*b-r-s*l
  let k:=y+s*(s-1)
  4≤s ∧ 3*s+4≤a ∧ a≤b ∧ r+(s*l+y)=a*b ∧ y+s*(s+1)<l ∧ a+b+2*s+k+3≤r ∧
    2*k≤l+p+1 ∧ p+1≤k ∧ p≤(a-3*s-3)*((b-2*s-4)/s)
instance (a b r s p:ℕ):Decidable (balance a b r s p):=by unfold balance;dsimp only;infer_instance
theorem fourSizes:balance 48 53 1729 8 58 ∧ balance 50 57 1897 9 54 ∧
    balance 51 56 1901 9 58 ∧ balance 53 54 1905 9 62:=by decide +kernel
variable {G:Type} {Z:Board c s G} {x:G}
abbrev Left (Z:Board c s G) (x:G) (h:Bool):=Test Z x ⊕ Fin (nF h) ⊕ Fin s
abbrev Right (Z:Board c s G) (x:G) (h:Bool):=Option (Point Z x ⊕ Fin (nS h) ⊕ Fin s)
def reserved (h:Bool):ℕ:=if h then 3 else 4
theorem countOdd (fr:balance a b r s p) (total:Fintype.card (Arc Z x)=p) (h:Bool):
    ∃ n,n+(2*s+1)+Fintype.card (Point Z x)+reserved h=r ∧
      Outside.Count a b s (a+b-2) r (s*(a+b-2)+(a*b-r-s*(a+b-2))) (a*b-r-s*(a+b-2)) n
        (p+1) 0 (Fintype.card (Left Z x h)) (Fintype.card (Right Z x h)):=by
  unfold balance at fr
  dsimp only at fr
  obtain ⟨ls,ha,ab,vol,gap,room,all,cap,_⟩:=fr
  have ca:=count Z x
  have ll:a+b-2+2=a+b:=by omega
  have f:nF h=reserved h+1:=by cases h <;> rfl
  have g:nS h+1=reserved h:=by cases h <;> rfl
  have res:reserved h≤4:=by cases h <;> decide
  simp only [Left,Right,Test,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
  refine ⟨r-(2*s+1)-Fintype.card (Point Z x)-reserved h,by omega,ll,by omega,ab,ls,vol,
    rfl,gap,by omega,by omega,by omega,by omega,by omega⟩
def key (A:Layout s a) (i:Fin s) (h:Bool):Fin a:=
  if h then pos (pad A) 0 i else extra A 2
theorem solved (fr:balance a b r s p) (total:Fintype.card (Arc Z x)=p) (h:Bool)
    (i:Fin s) (A:Layout s a) (B:Layout s b):
    ∃ n,n+(2*s+1)+Fintype.card (Point Z x)+reserved h=r ∧
      ∃ (f:Point Z x→Fin (a-2*s-4)) (g:Point Z x→Fin (b-2*s-4)),
        (pads (pad A) (pad B)).Killed (fstD A B h (f ∘ u) (g ∘ j))
          (sndD A B h f g (key A i h)) n 1:=by
  obtain ⟨n,eq,cnt⟩:=countOdd fr total h
  obtain ⟨f,g,fg⟩:=roomCells total.le fr.2.1 fr.2.2.2.2.2.2.2.2
  have dg:Function.Injective (fun t=>(f t,g t)):=by
    intro l k m
    exact Sum.inr.inj (fg (show (f (u (Sum.inr l)),g (j (Sum.inr l)))=
      (f (u (Sum.inr k)),g (j (Sum.inr k))) from m))
  have ne:key A i h≠extra A 0:=by cases h <;> simp [key,pos,pad,extra]
  have c':Outside.Count (Fintype.card (Fin a)) (Fintype.card (Fin b)) s (a+b-2) r
      (s*(a+b-2)+(a*b-r-s*(a+b-2))) (a*b-r-s*(a+b-2)) n (p+1) 0
      (Fintype.card (Left Z x h)) (Fintype.card (Right Z x h)):=by simpa only [Fintype.card_fin] using cnt
  refine ⟨n,eq,f,g,?_⟩
  exact (pads (pad A) (pad B)).resolve (uniform _ _) c' _ _
    (passFirst A B h (f:=f ∘ u) (g:=g ∘ j) fg) (passSecond A B h dg ne) one_ne_zero
#print axioms solved
end
end RectangularH3.Join914.Odd
