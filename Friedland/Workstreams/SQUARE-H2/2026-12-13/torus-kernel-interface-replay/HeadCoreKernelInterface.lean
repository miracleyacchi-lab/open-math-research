import ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort

/-! Kernel-level interface for compressed head-core certificates. The existing
Boolean checkers remain unchanged. No concrete anchor is proved by this file
without discharging its kernel hypotheses on the original integer matrices. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreKernelInterface

open Matrix HeadCoreFactorPort
open HeadCoreSupport (crossRegion)
open HeadCoreFiniteKernel (modM residual split_row borderMinor)
open scoped BigOperators

section Geometry
variable {a q h k : ℕ}

theorem spans_of_kernels (D : Data)
    (Hloc : ∀ (v : Fin (nc a h) → ℂ) (z : Fin q → Fin (nb a h) → ℂ),
      ((coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D).map (Int.castRingHom ℂ)).mulVec v=0 →
      (∀ b, ((localMatrix (a:=a) (h:=h) (k:=k) D b).map (Int.castRingHom ℂ)).mulVec
        (HeadCoreJointLift.localVec v (z b))=0) → v=0 ∧ ∀ b,z b=0)
    (Hcross : ∀ b c : Fin q,b≠c → ∀ v : Fin (nx a) → ℂ,
      ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ)).mulVec v=0 → v=0) :
    GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
  classical
  apply HeadCoreSupport.spans axisBlock pointOwner (Xc (h:=h) D) (Yc D) (Zc D)
    (supportedY D) (supportedZ D)
  · intro f H j hj
    obtain ⟨hc,hl⟩ := local_from_tests D f H
    obtain ⟨hv,hz⟩ := Hloc (fun j => f (coreAt j)) (fun b j => f (borderAt b j)) hc hl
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

theorem bounded_of_kernels (a m q h k : ℕ) (D : Data) (hm : m=q*2+h)
    (hr : SquareWidthAnchors.expected a m=q*a+k)
    (Hloc : ∀ (v : Fin (nc a h) → ℂ) (z : Fin q → Fin (nb a h) → ℂ),
      ((coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D).map (Int.castRingHom ℂ)).mulVec v=0 →
      (∀ b, ((localMatrix (a:=a) (h:=h) (k:=k) D b).map (Int.castRingHom ℂ)).mulVec
        (HeadCoreJointLift.localVec v (z b))=0) → v=0 ∧ ∀ b,z b=0)
    (Hcross : ∀ b c : Fin q,b≠c → ∀ v : Fin (nx a) → ℂ,
      ((crossMatrix (a:=a) (h:=h) (k:=k) D b c).map (Int.castRingHom ℂ)).mulVec v=0 → v=0) :
    SquareWidthAnchors.BoundedSquare a m := by
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q a k ≃ Fin (SquareWidthAnchors.expected a m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  exact GenericSquareGrowth.bounded_of_spans a m
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm
      (spans_of_kernels D Hloc Hcross))
end Geometry

section Scaling
variable {F : Type*} [Field F] {U V : Type*} [Fintype V]

theorem kernel_of_scaled (A N : Matrix U V F) (r : U → F) (d : V → F)
    (hr : ∀ i,r i≠0) (he : ∀ i j,N i j=r i*A i j*d j)
    (v : V → F) (hv : N.mulVec v=0) : A.mulVec (fun j => d j*v j)=0 := by
  funext i
  change (∑ j,A i j*(d j*v j))=0
  have h : (∑ j,N i j*v j)=0 := congrFun hv i
  have hs : r i*(∑ j,A i j*(d j*v j))=0 := by
    rw [Finset.mul_sum]
    simpa only [he,mul_assoc] using h
  exact (mul_eq_zero.mp hs).resolve_left (hr i)

theorem scaled_zero (A N : Matrix U V F) (r : U → F) (d : V → F)
    (hr : ∀ i,r i≠0) (hd : ∀ j,d j≠0) (he : ∀ i j,N i j=r i*A i j*d j)
    (hA : ∀ v,A.mulVec v=0 → v=0) (v : V → F) (hv : N.mulVec v=0) : v=0 := by
  have h := hA _ (kernel_of_scaled A N r d hr he v hv)
  funext j
  have hj : d j*v j=0 := congrFun h j
  exact (mul_eq_zero.mp hj).resolve_left (hd j)
end Scaling

section Local
variable {b c l s q : ℕ}
open HeadCorePackedCheck (E localOK local_sound borderRow residualRow)
open HeadCoreFiniteKernel (localVec)

private theorem base_replay_kernel (A : Matrix (Fin l) (Fin (b+c)) ℤ) (hb : b≤l)
    (v : Fin c → ZMod 1009) (z : Fin b → ZMod 1009)
    (ha : (modM A).mulVec (localVec v z)=0) :
    (RectangularReplay1009.asMod (E A hb)).mulVec (localVec v z)=0 := by
  have hp : (modM (HeadCorePackedCheck.permuted 1009 b A)).mulVec (localVec v z)=0 := by
    funext u
    exact congrFun ha (HeadCorePackedCheck.index (HeadCorePackedCheck.order 1009 l (b+c) b A) u)
  apply RectangularReplay1009.replay_kernel
  rw [RectangularReplay1009.asMod_ofMatrix]
  exact hp

theorem base_residual (A : Matrix (Fin l) (Fin (b+c)) ℤ) (hb : b≤l)
    (H : localOK A hb=true) (v : Fin c → ZMod 1009) (z : Fin b → ZMod 1009)
    (ha : (modM A).mulVec (localVec v z)=0) :
    (modM (residual (E A hb) (residualRow b l hb))).mulVec v=0 := by
  funext i
  have hh := congrFun (base_replay_kernel A hb v z ha) (residualRow b l hb i)
  rw [split_row] at hh
  have hzero : (∑ j : Fin b,RectangularReplay1009.asMod (E A hb) (residualRow b l hb i)
      (finSumFinEquiv (.inl j))*z j)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    let x : ℤ := RectangularReplay1009.entry (E A hb) (residualRow b l hb i)
      (finSumFinEquiv (.inl j))
    have hx : x % 1009=0 := (local_sound A hb H).2 i j
    have hm : ((x % 1009 : ℤ) : ZMod 1009)=(x : ZMod 1009) := ZMod.intCast_mod x 1009
    have hz : RectangularReplay1009.asMod (E A hb) (residualRow b l hb i)
        (finSumFinEquiv (.inl j))=0 := by
      change (x : ZMod 1009)=0
      rw [← hm,hx,Int.cast_zero]
    rw [hz,zero_mul]
  rw [hzero,zero_add] at hh
  exact hh

theorem base_border (A : Matrix (Fin l) (Fin (b+c)) ℤ) (hb : b≤l)
    (H : localOK A hb=true) (z : Fin b → ZMod 1009)
    (ha : (modM A).mulVec (localVec (0 : Fin c → ZMod 1009) z)=0) : z=0 := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  apply Matrix.mulVec_injective_iff_isUnit.mpr (local_sound A hb H).1
  rw [Matrix.mulVec_zero]
  funext j
  have hh := congrFun (base_replay_kernel A hb 0 z ha) (borderRow b l hb j)
  rw [split_row] at hh
  simpa [modM,borderMinor,Matrix.mulVec,dotProduct,RectangularReplay1009.asMod] using hh

/-- Selected minor of the actual residual stack; no repeated local replay. -/
def scaledStackMinor (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Matrix (Fin l) (Fin (b+c)) ℤ) (hb : b≤l)
    (d : Fin q → Fin (b+c) → ZMod 1009)
    (pick : Fin c → Fin s ⊕ (Fin q × Fin (l-b))) : Matrix (Fin c) (Fin c) (ZMod 1009) :=
  fun i j => match pick i with
    | .inl u => modM C u j
    | .inr (u,w) => modM (residual (E A hb) (residualRow b l hb)) w j *
        d u (finSumFinEquiv (.inr j))

theorem scaled_local_zero (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Matrix (Fin l) (Fin (b+c)) ℤ) (N : Fin q → Matrix (Fin l) (Fin (b+c)) ℤ)
    (hb : b≤l) (H : localOK A hb=true)
    (r : Fin q → Fin l → ZMod 1009) (d : Fin q → Fin (b+c) → ZMod 1009)
    (hr : ∀ i u,r i u≠0) (hd : ∀ i j,d i j≠0)
    (he : ∀ i u j,modM (N i) u j=r i u*modM A u j*d i j)
    (pick : Fin c → Fin s ⊕ (Fin q × Fin (l-b)))
    (Hstack : IsUnit (scaledStackMinor C A hb d pick))
    (v : Fin c → ZMod 1009) (z : Fin q → Fin b → ZMod 1009)
    (hc : (modM C).mulVec v=0) (ha : ∀ i,(modM (N i)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let dv (i : Fin q) (j : Fin c) := d i (finSumFinEquiv (.inr j))*v j
  let dz (i : Fin q) (j : Fin b) := d i (finSumFinEquiv (.inl j))*z i j
  have hbase (i : Fin q) : (modM A).mulVec (localVec (dv i) (dz i))=0 := by
    have hh := kernel_of_scaled (modM A) (modM (N i)) (r i) (d i) (hr i) (he i)
      (localVec v (z i)) (ha i)
    have eqv : (fun j => d i j*localVec v (z i) j)=localVec (dv i) (dz i) := by
      funext j
      obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).surjective j
      rcases u with u|u <;> simp [localVec,dv,dz]
    rw [eqv] at hh
    exact hh
  have hres (i : Fin q) := base_residual A hb H (dv i) (dz i) (hbase i)
  have hs : (scaledStackMinor C A hb d pick).mulVec v=0 := by
    funext i
    cases hp : pick i with
    | inl u => simpa [scaledStackMinor,Matrix.mulVec,dotProduct,hp] using congrFun hc u
    | inr u =>
      rcases u with ⟨j,w⟩
      simpa [scaledStackMinor,Matrix.mulVec,dotProduct,hp,dv,mul_assoc] using congrFun (hres j) w
  have hv : v=0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr Hstack
    rw [hs,Matrix.mulVec_zero]
  refine ⟨hv,?_⟩
  intro i
  have hvi : dv i=0 := by funext j; simp [dv,hv]
  have hi := hbase i
  rw [hvi] at hi
  have hz := base_border A hb H (dz i) hi
  funext j
  have hj : d i (finSumFinEquiv (.inl j))*z i j=0 := congrFun hz j
  exact (mul_eq_zero.mp hj).resolve_left (hd i _)
end Local

#print axioms bounded_of_kernels
#print axioms scaled_zero
#print axioms scaled_local_zero

end ResearchVerification.Friedland.SquareH2.HeadCoreKernelInterface
