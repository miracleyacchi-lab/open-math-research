import FBHallScaledQuota
import FBAutoHallRows

/- SOURCE ONLY, untested. Stronger positive row gate. This is NOT the older
HallRows proposition and does not imply its older sufficient A/B bound. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

section
variable {I:Type*} [Fintype I]

/-- Same literal original row data, replacing only the sufficient Hall gate. -/
def ScaledHallRows (a j E:ℕ) (o:I) (q p u v:I→ℕ) : Prop :=
  let m:=a-(j+1)
  let d:=q o
  1≤m ∧ 1≤d ∧ (∀i,0<q i) ∧ (∀i,q i≤d) ∧ p o=0 ∧ u o=0 ∧ v o=0 ∧
  (∑i,q i)=E+j+1 ∧ j*j≤∑i,p i ∧ (∀i,u i+v i≤m) ∧
  (∀i,i≠o→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
    p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
  scaledBalancedHallTest m d j u v

def scaledPayTest (m d j s Q k:ℕ) (u v:I→ℕ) : Prop :=
  let K:=(∑i,v i)/m
  let R:=(∑i,v i)%m
  let X0:=s*K+(s-(m-R))
  0<Q ∧ k≤Q ∧
    (Q*d)*(j*s-X0)+k*X0+(∑i,scaledLossCost Q k s (u i) (v i))≤
      Q*(∑i,min (u i) s)
end

/-- Only bounded s and bounded row choices. Testing endpoint ratios 0,1 and
C_i>0,delta_i/C_i is a sufficient executable test; no completeness needed. -/
def finiteScaledHallTest {b:ℕ} (m d j:ℕ) (u v:Fin b→ℕ) : Prop :=
  ∀s:Fin (m+1),
    let K:=(∑i,v i)/m
    let R:=(∑i,v i)%m
    let X0:=s.val*K+(s.val-(m-R))
    j*s.val≤X0 ∨
      scaledPayTest m d j s.val 1 0 u v ∨
      scaledPayTest m d j s.val 1 1 u v ∨
      ∃i:Fin b, let C:=min (v i) s.val
        scaledPayTest m d j s.val C (C-(s.val-u i)) u v

theorem finiteScaledHallTest_sound {b:ℕ} (m d j:ℕ) (u v:Fin b→ℕ)
    (hit:finiteScaledHallTest m d j u v) : scaledBalancedHallTest m d j u v := by
  intro s hs
  have h:=hit ⟨s,Nat.lt_succ_of_le hs⟩
  rcases h with hzero | hA | hB | ⟨i,hi⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨1,0,hA⟩
  · exact Or.inr ⟨1,1,hB⟩
  · exact Or.inr ⟨min (v i) s,min (v i) s-(s-u i),hi⟩

/-- Exact same deterministic original q,p,u,v as accepted FBAutoHallRows.
All literal row inequalities are checked directly. Only Hall gate stronger. -/
def autoScaledHallRowsTest (a n E j:ℕ):Prop :=
  let q:=autoQ n E j
  let p:=autoP n j
  let d:=q 0
  let u:=autoU a n E j
  let v:=autoV a n E j
  0<n ∧ n+1≤E+j+1 ∧ j≤n ∧ 1≤a-(j+1) ∧
  (∀i:Fin (n+1),u i+v i≤a-(j+1)) ∧
  (∀i:Fin (n+1),i≠0→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
    p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
  finiteScaledHallTest (a-(j+1)) d j u v

theorem autoScaledHallRowsTest_sound (a n E j:ℕ) (hit:autoScaledHallRowsTest a n E j) :
    ScaledHallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := by
  obtain ⟨hn,hT,hj,hm,fit,rows,hall⟩:=hit
  obtain ⟨_,qt,qbound⟩:=balancedHeightRows_spec n (E+j+1) hn hT
  obtain ⟨p0,pt,_⟩:=balancedPaymentRows_spec n j hn hj
  exact ⟨hm,(qbound 0).1,(fun i=>(qbound i).1),(fun i=>(qbound i).2),
    p0,by simp [autoU,scoreU],by simp [autoV,scoreV],qt,pt.symm.le,fit,rows,
    finiteScaledHallTest_sound _ _ _ _ _ hall⟩

def autoScaledHallRowsDecidable (a n E j:ℕ):Decidable (autoScaledHallRowsTest a n E j) := by
  unfold autoScaledHallRowsTest finiteScaledHallTest scaledPayTest
  infer_instance

def autoScaledHallRowsCheck (a n E j:ℕ):Bool :=
  @decide (autoScaledHallRowsTest a n E j) (autoScaledHallRowsDecidable a n E j)

theorem autoScaledHallRowsCheck_sound (a n E j:ℕ) (hit:autoScaledHallRowsCheck a n E j=true) :
    ScaledHallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := by
  apply autoScaledHallRowsTest_sound
  unfold autoScaledHallRowsCheck at hit
  exact @of_decide_eq_true (autoScaledHallRowsTest a n E j) (autoScaledHallRowsDecidable a n E j) hit

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.finiteScaledHallTest_sound
#print axioms RectangularH3.DotFBWeighted.autoScaledHallRowsTest_sound
#print axioms RectangularH3.DotFBWeighted.autoScaledHallRowsDecidable
#print axioms RectangularH3.DotFBWeighted.autoScaledHallRowsCheck_sound
