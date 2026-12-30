import FBHallShiftedQuota
import FBAutoHallRows

/- SOURCE ONLY, untested. Stronger positive row gate. This is NOT the older
HallRows proposition and does not imply its older sufficient A/B bound. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

section
variable {I:Type*} [Fintype I]

/-- Same literal original row data, replacing only the sufficient Hall gate. -/
def ShiftedHallRows (a j E:ℕ) (o:I) (q p u v:I→ℕ) : Prop :=
  let m:=a-(j+1)
  let d:=q o
  1≤m ∧ 1≤d ∧ (∀i,0<q i) ∧ (∀i,q i≤d) ∧ p o=0 ∧ u o=0 ∧ v o=0 ∧
  (∑i,q i)=E+j+1 ∧ j*j≤∑i,p i ∧ (∀i,u i+v i≤m) ∧
  (∀i,i≠o→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
    p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
  shiftedBalancedHallTest m d j u v

def shiftedPayTest (m d j s Q k:ℕ) (u v:I→ℕ) : Prop :=
  let K:=(∑i,v i)/m
  let R:=(∑i,v i)%m
  let X0:=s*K+(s-(m-R))
  let Fsum:=∑i,forcedOverlap m s (v i)
  let Y0:=X0-Fsum
  let T:=j*s-Fsum
  0<Q ∧ k≤Q ∧
    (Q*d)*(T-Y0)+k*Y0+(∑i,shiftedLossCost m Q k s (u i) (v i))≤
      Q*(∑i,min (u i) (s-forcedOverlap m s (v i)))
end

/-- Only bounded s and bounded row choices. Testing endpoint ratios 0,1 and
C_i>0,delta_i/C_i is a sufficient executable test; no completeness needed. -/
def finiteShiftedHallTest {b:ℕ} (m d j:ℕ) (u v:Fin b→ℕ) : Prop :=
  ∀s:Fin (m+1),
    let K:=(∑i,v i)/m
    let R:=(∑i,v i)%m
    let X0:=s.val*K+(s.val-(m-R))
    let Fsum:=∑i,forcedOverlap m s.val (v i)
    let Y0:=X0-Fsum
    let T:=j*s.val-Fsum
    T≤Y0 ∨
      shiftedPayTest m d j s.val 1 0 u v ∨
      shiftedPayTest m d j s.val 1 1 u v ∨
      ∃i:Fin b, let A:=forcedOverlap m s.val (v i)
        let C:=min (v i) s.val-A
        shiftedPayTest m d j s.val C (C-(s.val-A-u i)) u v

theorem finiteShiftedHallTest_sound {b:ℕ} (m d j:ℕ) (u v:Fin b→ℕ)
    (hit:finiteShiftedHallTest m d j u v) : shiftedBalancedHallTest m d j u v := by
  intro s hs
  have h:=hit ⟨s,Nat.lt_succ_of_le hs⟩
  rcases h with hzero | hA | hB | ⟨i,hi⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨1,0,hA⟩
  · exact Or.inr ⟨1,1,hB⟩
  · let A:=forcedOverlap m s (v i)
    let C:=min (v i) s-A
    exact Or.inr ⟨C,C-(s-A-u i),hi⟩

/-- Four potential ordinary (q,p) types, no enumeration of actual rows
for ratio selection. Even if a type is absent, its ratio is safe: the payoff
inequality still uses the exact actual u,v sums. -/
def paletteV (a n j d:ℕ) (h p:Fin 2):ℕ :=
  let q:=d-h.val
  let P:=j*j/n+p.val
  rowMinV a (a-(j+1)) d j q P (scoreWeight a d j q P)

def paletteU (a n j d:ℕ) (h p:Fin 2):ℕ :=
  scoreWeight a d j (d-h.val) (j*j/n+p.val)-d*paletteV a n j d h p

def paletteQ (a n j d m s:ℕ) (h p:Fin 2):ℕ :=
  let v:=paletteV a n j d h p
  min v s-forcedOverlap m s v

def paletteK (a n j d m s:ℕ) (h p:Fin 2):ℕ :=
  paletteQ a n j d m s h p-
    (s-forcedOverlap m s (paletteV a n j d h p)-paletteU a n j d h p)

/-- Only six ratio candidates per s: two endpoints and four potential types.
No physical labels enumerated; actual row sums remain exact. -/
def paletteShiftedHallTest {b:ℕ} (a n m d j:ℕ) (u v:Fin b→ℕ) : Prop :=
  ∀s:Fin (m+1),
    let K:=(∑i,v i)/m
    let R:=(∑i,v i)%m
    let X0:=s.val*K+(s.val-(m-R))
    let Fsum:=∑i,forcedOverlap m s.val (v i)
    let Y0:=X0-Fsum
    let T:=j*s.val-Fsum
    T≤Y0 ∨
      shiftedPayTest m d j s.val 1 0 u v ∨
      shiftedPayTest m d j s.val 1 1 u v ∨
      ∃h p:Fin 2, shiftedPayTest m d j s.val
        (paletteQ a n j d m s.val h p) (paletteK a n j d m s.val h p) u v

theorem paletteShiftedHallTest_sound {b:ℕ} (a n m d j:ℕ) (u v:Fin b→ℕ)
    (hit:paletteShiftedHallTest a n m d j u v) : shiftedBalancedHallTest m d j u v := by
  intro s hs
  have h:=hit ⟨s,Nat.lt_succ_of_le hs⟩
  rcases h with hzero | hA | hB | ⟨ih,ip,hij⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨1,0,hA⟩
  · exact Or.inr ⟨1,1,hB⟩
  · exact Or.inr ⟨paletteQ a n j d m s ih ip,paletteK a n j d m s ih ip,hij⟩

/-- Exact same deterministic original q,p,u,v as accepted FBAutoHallRows.
All literal row inequalities are checked directly. Only Hall gate stronger. -/
def autoShiftedHallRowsTest (a n E j:ℕ):Prop :=
  let q:=autoQ n E j
  let p:=autoP n j
  let d:=q 0
  let u:=autoU a n E j
  let v:=autoV a n E j
  0<n ∧ n+1≤E+j+1 ∧ j≤n ∧ 1≤a-(j+1) ∧
  (∀i:Fin (n+1),u i+v i≤a-(j+1)) ∧
  (∀i:Fin (n+1),i≠0→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
    p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
  paletteShiftedHallTest a n (a-(j+1)) d j u v

theorem autoShiftedHallRowsTest_sound (a n E j:ℕ) (hit:autoShiftedHallRowsTest a n E j) :
    ShiftedHallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := by
  obtain ⟨hn,hT,hj,hm,fit,rows,hall⟩:=hit
  obtain ⟨_,qt,qbound⟩:=balancedHeightRows_spec n (E+j+1) hn hT
  obtain ⟨p0,pt,_⟩:=balancedPaymentRows_spec n j hn hj
  exact ⟨hm,(qbound 0).1,(fun i=>(qbound i).1),(fun i=>(qbound i).2),
    p0,by simp [autoU,scoreU],by simp [autoV,scoreV],qt,pt.symm.le,fit,rows,
    paletteShiftedHallTest_sound _ _ _ _ _ _ _ hall⟩

def autoShiftedHallRowsDecidable (a n E j:ℕ):Decidable (autoShiftedHallRowsTest a n E j) := by
  unfold autoShiftedHallRowsTest paletteShiftedHallTest shiftedPayTest
  infer_instance

def autoShiftedHallRowsCheck (a n E j:ℕ):Bool :=
  @decide (autoShiftedHallRowsTest a n E j) (autoShiftedHallRowsDecidable a n E j)

theorem autoShiftedHallRowsCheck_sound (a n E j:ℕ) (hit:autoShiftedHallRowsCheck a n E j=true) :
    ShiftedHallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := by
  apply autoShiftedHallRowsTest_sound
  unfold autoShiftedHallRowsCheck at hit
  exact @of_decide_eq_true (autoShiftedHallRowsTest a n E j) (autoShiftedHallRowsDecidable a n E j) hit

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.finiteShiftedHallTest_sound
#print axioms RectangularH3.DotFBWeighted.paletteShiftedHallTest_sound
#print axioms RectangularH3.DotFBWeighted.autoShiftedHallRowsTest_sound
#print axioms RectangularH3.DotFBWeighted.autoShiftedHallRowsDecidable
#print axioms RectangularH3.DotFBWeighted.autoShiftedHallRowsCheck_sound
