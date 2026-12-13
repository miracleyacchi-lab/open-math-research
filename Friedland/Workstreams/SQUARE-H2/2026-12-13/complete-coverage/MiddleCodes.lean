import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionArithmeticBundle
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompactScheduleBridge
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompleteCoverage

/-! The forty even middle anchors omitted from the earlier 880-case
inventory. Use one formula, cap four, no individual group rows. -/
namespace ResearchVerification.Friedland.SquareH2.MiddleCodes

open CompactCarry CompactCarryFast SquareWidthAnchors

def code (a m : ℕ) : Code :=
  ⟨a,m,0,0,(5^(a/2+1)-1)/2,0⟩

def middleCode (i : Fin 40) : Code :=
  let p := CompleteCoverage.middle[i.val]?.getD (0,0)
  code p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch0 : ∀ j : Fin 10,
    fastCheck (middleCode ⟨0+j.val,by omega⟩)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch1 : ∀ j : Fin 10,
    fastCheck (middleCode ⟨10+j.val,by omega⟩)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch2 : ∀ j : Fin 10,
    fastCheck (middleCode ⟨20+j.val,by omega⟩)=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch3 : ∀ j : Fin 10,
    fastCheck (middleCode ⟨30+j.val,by omega⟩)=true := by
  decide +kernel

theorem all_checks (i : Fin 40) : fastCheck (middleCode i)=true := by
  let n := i.val
  have hn : n < 40 := i.isLt
  change fastCheck (middleCode ⟨n,hn⟩)=true
  by_cases h0 : n < 10
  · have H := batch0 ⟨n-0,by omega⟩
    have he : (⟨0+(n-0),by omega⟩ : Fin 40)=⟨n,hn⟩ := by
      apply Fin.ext
      change 0+(n-0)=n
      omega
    simpa only [he] using H
  by_cases h1 : n < 20
  · have H := batch1 ⟨n-10,by omega⟩
    have he : (⟨10+(n-10),by omega⟩ : Fin 40)=⟨n,hn⟩ := by
      apply Fin.ext
      change 10+(n-10)=n
      omega
    simpa only [he] using H
  by_cases h2 : n < 30
  · have H := batch2 ⟨n-20,by omega⟩
    have he : (⟨20+(n-20),by omega⟩ : Fin 40)=⟨n,hn⟩ := by
      apply Fin.ext
      change 20+(n-20)=n
      omega
    simpa only [he] using H
  have H := batch3 ⟨n-30,by omega⟩
  have he : (⟨30+(n-30),by omega⟩ : Fin 40)=⟨n,hn⟩ := by
    apply Fin.ext
    change 30+(n-30)=n
    omega
  simpa only [he] using H

set_option maxRecDepth 100000 in
theorem all_even (i : Fin 40) : (middleCode i).a%2=0 := by
  have H : ∀ j : Fin 40,(middleCode j).a%2=0 := by decide +kernel
  exact H i

theorem bounded (i : Fin 40) :
    BoundedSquare (middleCode i).a (middleCode i).m :=
  CompactScheduleBridge.even_of_check _ (all_even i) (fast_sound _ (all_checks i))

#print axioms all_checks
#print axioms bounded
end ResearchVerification.Friedland.SquareH2.MiddleCodes
