import ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort

/-! Offline candidate for the retained head/core proof. Explicit row
selections remove the untrusted search from the kernel computation.
No injectivity assumption on the selection is needed: every selected
row still belongs to the original homogeneous system. -/
namespace ResearchVerification.Friedland.SquareH2.FixedHeadCoreCheck

open Matrix HeadCoreFiniteKernel
open HeadCorePackedCheck (trace borderRow residualRow identityTrace)

variable {s h b c l : ℕ}

open scoped BigOperators

def selectRows (A : Matrix (Fin l) (Fin (b+c)) ℤ)
    (o : Fin l → Fin l) : Matrix (Fin l) (Fin (b+c)) ℤ :=
  fun i j => A (o i) j

def E (A : Matrix (Fin l) (Fin (b+c)) ℤ)
    (o : Fin l → Fin l) (hb : b≤l) : Tab l b c :=
  reduced (selectRows A o) (trace b c l hb)

def localOK (A : Matrix (Fin l) (Fin (b+c)) ℤ)
    (o : Fin l → Fin l) (hb : b≤l) : Bool :=
  let T := E A o hb
  CompactElimination1009.check
    (CompactElimination1009.ofMatrix (borderMinor T (borderRow b l hb))) [] &&
  (List.finRange (l-b)).all (fun i =>
    (List.finRange b).all (fun j =>
      decide (RectangularReplay1009.entry T (residualRow b l hb i)
        (finSumFinEquiv (.inl j)) % 1009=0)))

theorem local_sound (A : Matrix (Fin l) (Fin (b+c)) ℤ)
    (o : Fin l → Fin l) (hb : b≤l) (H : localOK A o hb=true) :
    IsUnit (modM (borderMinor (E A o hb) (borderRow b l hb))) ∧
    ∀ i j,RectangularReplay1009.entry (E A o hb) (residualRow b l hb i)
      (finSumFinEquiv (.inl j))%1009=0 := by
  obtain ⟨hB,hZ⟩ := Bool.and_eq_true_iff.mp H
  refine ⟨check_unit _ [] hB,?_⟩
  intro i j
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hZ i (List.mem_finRange i)) j (List.mem_finRange j))

def stackOK (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ)
    (o : Fin h → Fin l → Fin l) (hb : b≤l)
    (choose : Fin c → Fin s ⊕ (Fin h × Fin (l-b))) : Bool :=
  CompactElimination1009.check (CompactElimination1009.ofMatrix
    (stackMinor C (fun i => E (A i) (o i) hb) (residualRow b l hb) choose))
    (identityTrace c)

theorem local_zero_checked (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ)
    (o : Fin h → Fin l → Fin l) (hb : b≤l)
    (choose : Fin c → Fin s ⊕ (Fin h × Fin (l-b)))
    (H : ∀ i,localOK (A i) (o i) hb=true)
    (Hstack : stackOK C A o hb choose=true)
    (v : Fin c → ZMod 1009) (z : Fin h → Fin b → ZMod 1009)
    (hc : (modM C).mulVec v=0)
    (ha : ∀ i,(modM (A i)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  have hp (i : Fin h) :
      (modM (selectRows (A i) (o i))).mulVec (localVec v (z i))=0 := by
    funext u
    exact congrFun (ha i) (o i u)
  exact local_zero C (fun i => selectRows (A i) (o i)) (fun _ => trace b c l hb)
    (borderRow b l hb) (residualRow b l hb) choose
    (fun i => (local_sound (A i) (o i) hb (H i)).2)
    (fun i => (local_sound (A i) (o i) hb (H i)).1)
    (check_unit _ (identityTrace c) Hstack) v z hc hp

#print axioms local_zero_checked

def crossOK {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (o : Fin n → Fin n) : Bool :=
  CompactElimination1009.check
    (CompactElimination1009.ofMatrix (fun (i j : Fin n) => A (o i) j))
    (identityTrace n)

theorem cross_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (o : Fin n → Fin n) (H : crossOK A o=true) (v : Fin n → ℂ)
    (hv : (A.map (Int.castRingHom ℂ)).mulVec v=0) : v=0 := by
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => A (o i) j
  have hp : (B.map (Int.castRingHom ℂ)).mulVec v=0 := by
    funext i
    exact congrFun hv (o i)
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    (CompactElimination1009.complex_unit B (identityTrace n) H)
  rw [hp,Matrix.mulVec_zero]

#print axioms cross_zero

end ResearchVerification.Friedland.SquareH2.FixedHeadCoreCheck

namespace ResearchVerification.Friedland.SquareH2.FixedHeadCoreFactorPort

open Matrix HeadCoreFactorPort
open HeadCoreSupport (inside covered crossRegion)

variable {a q h k : ℕ}

/-! Same support argument as HeadCoreFactorPort.spans, with the two
kernel obligations exposed independently of the row-order algorithm. -/
theorem spans_of_kernels (D : Data)
    (Hlocal : ∀ (v : Fin (nc a h) → ℂ) (z : Fin q → Fin (nb a h) → ℂ),
      ((coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D).map (Int.castRingHom ℂ)).mulVec v=0 →
      (∀ b,((localMatrix (a:=a) (h:=h) (k:=k) D b).map (Int.castRingHom ℂ)).mulVec
        (HeadCoreJointLift.localVec v (z b))=0) → v=0 ∧ ∀ b,z b=0)
    (Hcross : ∀ b c : Fin q,b≠c → ∀ v : Fin (nx a) → ℂ,
      ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ)).mulVec v=0 → v=0) :
    GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
  classical
  apply HeadCoreSupport.spans axisBlock pointOwner (Xc (h:=h) D) (Yc D) (Zc D)
    (supportedY D) (supportedZ D)
  · intro f H j hj
    obtain ⟨hc,hl⟩ := local_from_tests D f H
    obtain ⟨hv,hz⟩ := Hlocal (fun j => f (coreAt j)) (fun b j => f (borderAt b j)) hc hl
    rcases j with ⟨i,u,v⟩
    rcases u with ⟨b,u⟩|u <;> rcases v with ⟨c,v⟩|v
    · have he : b=c := by simpa [HeadCoreSupport.covered,axisBlock] using hj
      subst c
      have hh := congrFun (hz b) (brCode (i,.inl (u,.inl v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz b) (brCode (i,.inl (u,.inr v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz c) (brCode (i,.inr (u,v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun hv (crCode (i,u,v))
      simpa [coreAt] using hh
  · intro b c hbc f hsupport H
    have h0 := Hcross b c hbc _ (cross_from_test D b c f H hsupport)
    funext j
    by_cases hj : crossRegion axisBlock b c j.2.1 j.2.2
    · obtain ⟨i,rfl⟩ := cross_range b c j hj
      exact congrFun h0 i
    · exact hsupport j hj

/-- Explicit selections are merely inputs to checked Boolean certificates.
No external row order or full-rank assertion is assumed. -/
theorem bounded_fixed (a m q h k : ℕ) (D : Data) (hm : m=q*2+h)
    (hr : SquareWidthAnchors.expected a m=q*a+k)
    (hb : nb a h≤nl a h k)
    (o : Fin q → Fin (nl a h k) → Fin (nl a h k))
    (choose : Fin (nc a h) → Fin (ns a h k) ⊕ (Fin q × Fin (nl a h k-nb a h)))
    (ox : Fin q → Fin q → Fin (nx a) → Fin (nx a))
    (Hloc : ∀ b : Fin q,FixedHeadCoreCheck.localOK
      (localMatrix (a:=a) (h:=h) (k:=k) D b) (o b) hb=true)
    (Hstack : FixedHeadCoreCheck.stackOK (coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D)
      (localMatrix D) o hb choose=true)
    (Hcross : ∀ b c : Fin q,b≠c → FixedHeadCoreCheck.crossOK
      (crossMatrix (a:=a) (h:=h) (k:=k) D b c) (ox b c)=true) :
    SquareWidthAnchors.BoundedSquare a m := by
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q a k ≃ Fin (SquareWidthAnchors.expected a m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  have hS : GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
    apply spans_of_kernels D
    · exact HeadCoreJointLift.complex_local_zero (coreMatrix (q:=q) D) (localMatrix D)
        (FixedHeadCoreCheck.local_zero_checked _ _ o hb choose Hloc Hstack)
    · intro b c hbc
      exact FixedHeadCoreCheck.cross_zero _ (ox b c) (Hcross b c hbc)
  exact GenericSquareGrowth.bounded_of_spans a m
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm hS)

#print axioms spans_of_kernels
#print axioms bounded_fixed

end ResearchVerification.Friedland.SquareH2.FixedHeadCoreFactorPort
