import X2ActualNormalizedReceiver0203
import X2ActualFullFreeOrbit0134

namespace RectangularH3.X2
open RectangularH3.X1
noncomputable section
variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [DecidableEq (rawBasic0134 (B:=B))]

def X2RawReceiver0134.installBasicZ0245
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (s : Finset (rawBasic0134 (B:=B))) (z : s→J₀→K) :
    X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC :=
  { A with donor := fun u =>
    { A.donor u with z := fun l =>
      match l with
      | .inl b => if h : (⟨u,b⟩ : rawBasic0134 (B:=B))∈s then z ⟨⟨u,b⟩,h⟩ else (A.donor u).z (.inl b)
      | .inr e => (A.donor u).z (.inr e) } }

omit [Field K] in
theorem install_z_of_not_owner0245
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (s : Finset (rawBasic0134 (B:=B))) (z : s→J₀→K) (u : G)
    (hu : ∀ l : s, l.val.1 ≠ u) : ((A.installBasicZ0245 s z).donor u).z = (A.donor u).z := by
  funext l
  cases l with
  | inr e => rfl
  | inl b =>
    have hn : (⟨u,b⟩ : rawBasic0134 (B:=B))∉s := fun hb => hu ⟨⟨u,b⟩,hb⟩ rfl
    simp [X2RawReceiver0134.installBasicZ0245,hn]

variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]

omit [∀u,Fintype (Q u)] [∀u,Fintype (T u)] in
theorem basic_install_same_core0245
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (s : Finset (rawBasic0134 (B:=B))) (z : s→J→K) (i j : G)
    (hi : ∀ l : s,l.val.1≠i) :
    (A.installBasicZ0245 s z).core i j = A.core i j := by
  have hi' := install_z_of_not_owner0245 A s z i hi
  have hdon : (A.installBasicZ0245 s z).donor i = A.donor i := by
    cases hA : A.donor i
    simp [X2RawReceiver0134.installBasicZ0245,hA] at hi' ⊢
    exact hi'
  funext m r
  rcases m with (m | m)
  · change primaryColumn0134 ((A.installBasicZ0245 s z).donor i) (A.w i) (A.wp i) m r =
      primaryColumn0134 (A.donor i) (A.w i) (A.wp i) m r
    rw [hdon]
  · cases m <;> rfl

theorem install_same_native_guard0245
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (s : Finset (rawBasic0134 (B:=B))) (z : s→J₀→K) (g p : G)
    (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (hg : ∀ l : s,l.val.1≠g) (hp : ∀ l : s,l.val.1≠p)
    (h : NativePivotGuard0203 A g p SY SZ) :
    NativePivotGuard0203 (A.installBasicZ0245 s z) g p SY SZ := by
  refine ⟨h.yTop,?_,h.slopeDistinct,h.anchorOffBasic,h.anchorOffStar⟩
  unfold nativeZUsed0203
  rw [install_z_of_not_owner0245 A s z g hg,install_z_of_not_owner0245 A s z p hp]
  exact h.zTop

/-- Return the actual z chosen by same-H0 Rado to the original coordinates
without touching used third owner frames or leading donor basic columns. -/
theorem native_install_basic_z0245
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ)
    (s : Finset (rawBasic0134 (B:=B))) (z : s→J→K)
    (hg : ∀ l : s,l.val.1≠g) (hp : ∀ l : s,l.val.1≠p) (hi : ∀ l : s,l.val.1≠i) :
    let R := normalizedPhysicalRow0203 A g p SY SZ h
    ∃ A' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC,
    ∃ h' : NativePivotGuard0203 A' g p SY SZ,
       (∀ u,(A'.donor u).y=(A.donor u).y) ∧
       (∀ u,(A'.donor u).slope=(A.donor u).slope) ∧
       (let R' := normalizedPhysicalRow0203 A' g p SY SZ h'
        R'.core i j=R.core i j ∧
        ∀ l : s, ordinary0134 (R'.donor l.val.1) (.inl l.val.2) =
          freeThirdColumn0134 (R.freeBasicY l) (z l)) := by
  let zz : s→J₀→K := fun l => SZ.symm (0,z l)
  let A' := A.installBasicZ0245 s zz
  let h' := install_same_native_guard0245 A s zz g p SY SZ hg hp h
  refine ⟨A',h',fun _ => rfl,fun _ => rfl,?_⟩
  have eqZ : nativeZUsed0203 A' g p = nativeZUsed0203 A g p := by
    unfold nativeZUsed0203 A'
    rw [install_z_of_not_owner0245 A s zz g hg, install_z_of_not_owner0245 A s zz p hp]
  have qp : actualNormalizedQuot0203 SZ (nativeZUsed0203 A' g p) h'.zTop =
      actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) h.zTop := by
    have eqQ (L L' : ((Site0203 B Q T g ⊕ Site0203 B Q T p) → K) →ₗ[K] (J₀→K))
        (e : L=L') (hL : Function.Bijective (frameTop0203 SZ L))
        (hL' : Function.Bijective (frameTop0203 SZ L')) :
        actualNormalizedQuot0203 SZ L hL = actualNormalizedQuot0203 SZ L' hL' := by
      subst L'
      rfl
    exact eqQ _ _ eqZ h'.zTop h.zTop
  have honto (l : s) : actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) h.zTop (zz l)=z l := by
    unfold actualNormalizedQuot0203 zz
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,SZ.apply_symm_apply]
    simp
  let R := normalizedPhysicalRow0203 A g p SY SZ h
  let R' := normalizedPhysicalRow0203 A' g p SY SZ h'
  have hRecord : R' = R.installBasicZ0245 s z := by
    unfold R' R normalizedPhysicalRow0203
    rw [qp]
    simp only [A',X2RawReceiver0134.installBasicZ0245,LiteralDonor0134.project,Function.comp_apply]
    congr 1
    funext u
    congr 1
    funext l
    cases l with
    | inr e => rfl
    | inl b =>
      by_cases hb : (⟨u,b⟩ : rawBasic0134 (B:=B))∈s
      · simpa [hb] using honto ⟨⟨u,b⟩,hb⟩
      · simp [hb]
  change R'.core i j=R.core i j ∧ ∀ l : s,
    ordinary0134 (R'.donor l.val.1) (.inl l.val.2) = freeThirdColumn0134 (R.freeBasicY l) (z l)
  rw [hRecord]
  refine ⟨basic_install_same_core0245 R s z i j hi,?_⟩
  intro l
  funext r
  change (R.freeBasicY l r.1) *
      ((R.installBasicZ0245 s z).donor l.val.1).z (.inl l.val.2) r.2 =
    (R.freeBasicY l r.1) * z l r.2
  simp [X2RawReceiver0134.installBasicZ0245,l.property]

#print axioms basic_install_same_core0245
#print axioms install_same_native_guard0245
#print axioms native_install_basic_z0245
end
end RectangularH3.X2
