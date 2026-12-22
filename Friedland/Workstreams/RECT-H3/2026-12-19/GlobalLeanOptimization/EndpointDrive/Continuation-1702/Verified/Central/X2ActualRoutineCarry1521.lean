import X2NativeExtraRecord1521

namespace RectangularH3.X2
open RectangularH3.X1
noncomputable section
variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [DecidableEq (Sigma (fun u => Q u⊕T u))]

omit [∀u,Fintype (Q u)] [∀u,Fintype (T u)] in
private theorem literal_extra_install_keeps_core1521
    (R : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : Finset (Sigma (fun u => Q u⊕T u))) (y : s→I→K) (z : s→J→K)
    (hj : ∀ l : s,l.val.1≠j)
    (hi : ∀ t : T i,(⟨i,Sum.inr t⟩ : Sigma (fun u => Q u⊕T u))∉s) :
    (R.installExtraYZ1521 s y z).core i j = R.core i j := by
  have hd := installed_extra_other_owner1521 R s y z j hj
  funext m x
  rcases m with (m|m)
  · change primaryColumn0134 ((R.installExtraYZ1521 s y z).donor i) (R.w i) (R.wp i) m x =
      primaryColumn0134 (R.donor i) (R.w i) (R.wp i) m x
    cases m with
    | basicOrd b => rfl
    | specialOrd t =>
      simp only [primaryColumn0134,ordinary0134,X2RawReceiver0134.installExtraYZ1521,dif_neg (hi t)]
    | basicDiff b w => rfl
    | specialDiff t w =>
      simp only [primaryColumn0134,primaryDifference0134,X2RawReceiver0134.installExtraYZ1521,dif_neg (hi t)]
  · change secondaryColumn0134 ((R.installExtraYZ1521 s y z).donor j) (R.anchor j) (R.w j) (R.wc j) m x =
      secondaryColumn0134 (R.donor j) (R.anchor j) (R.w j) (R.wc j) m x
    rw [hd]

/-- Replace only unused extra ordinary marks on the literal native
record. Primary i regular extras are allowed, but i stars are protected. The exceptional secondary owner j is forbidden, since
all its outgoing routine marks already occur in H0. The two removed
owners are forbidden, protecting both native normalizers. -/
theorem native_install_extra_yz1521
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ)
    (s : Finset (Sigma (fun u => Q u ⊕ T u))) (yr : s→I₀→K) (y : s→I→K) (z : s→J→K)
    (hg : ∀ l : s,l.val.1≠g) (hp : ∀ l : s,l.val.1≠p) (hj : ∀ l : s,l.val.1≠j)
    (hi : ∀ t : T i,(⟨i,Sum.inr t⟩ : Sigma (fun u => Q u⊕T u))∉s)
    (hY : ∀ l, actualNormalizedQuot0203 SY (nativeYMarked0203 A g) h.yTop (yr l)=y l) :
    let R := normalizedPhysicalRow0203 A g p SY SZ h
    let A' := A.installExtraYZ1521 s yr (fun l => SZ.symm (0,z l))
    ∃ h' : NativePivotGuard0203 A' g p SY SZ,
      let R' := normalizedPhysicalRow0203 A' g p SY SZ h'
      R'.core i j = R.core i j ∧
      (∀ u (b : B u), ordinary0134 (R'.donor u) (.inl b)=ordinary0134 (R.donor u) (.inl b)) ∧
      ∀ l : s, ordinary0134 (R'.donor l.val.1) (extraSite1521 B Q T l.val) =
        freeThirdColumn0134 (y l) (z l) := by
  intro R A'
  obtain ⟨h',hRead⟩ := native_install_extra_record1521 A g p SY SZ h s yr y z hg hp hY
  refine ⟨h',?_⟩
  change ((normalizedPhysicalRow0203 A' g p SY SZ h').core i j = R.core i j) ∧
      (∀ u (b : B u), ordinary0134 ((normalizedPhysicalRow0203 A' g p SY SZ h').donor u) (.inl b)=
        ordinary0134 (R.donor u) (.inl b)) ∧
      ∀ l : s, ordinary0134 ((normalizedPhysicalRow0203 A' g p SY SZ h').donor l.val.1)
        (extraSite1521 B Q T l.val) = freeThirdColumn0134 (y l) (z l)
  rw [hRead]
  refine ⟨literal_extra_install_keeps_core1521 R i j s y z hj hi,fun _ _ => rfl,?_⟩
  rintro ⟨⟨u,q⟩,hm⟩
  funext x
  simp only [extraSite1521,ordinary0134,X2RawReceiver0134.installExtraYZ1521,dif_pos hm,
    freeThirdColumn_apply0134]

#print axioms native_install_extra_yz1521
end
end RectangularH3.X2
