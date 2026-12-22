import X2ActualBasicZInstall0245

namespace RectangularH3.X2
open RectangularH3.X1
noncomputable section
variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [DecidableEq (Sigma (fun u => Q u ⊕ T u))]

/-- The physical label of an extra ordinary column, including non-protected
star sites and excluding basic marks by the type of the label. -/
abbrev extraSite1521 (B Q T : G→Type*) (l : Sigma (fun u => Q u⊕T u)) : Site0203 B Q T l.1 :=
  Sum.inr l.2

def X2RawReceiver0134.installExtraYZ1521
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (s : Finset (Sigma (fun u => Q u ⊕ T u)))
    (y : s→I₀→K) (z : s→J₀→K) :
    X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC :=
  { A with donor := fun u => { A.donor u with
    y := fun l => match l with
      | .inr q => if h : (⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∈s then y ⟨⟨u,q⟩,h⟩ else (A.donor u).y l
      | _ => (A.donor u).y l
    z := fun l => match l with
      | .inr q => if h : (⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∈s then z ⟨⟨u,q⟩,h⟩ else (A.donor u).z l
      | _ => (A.donor u).z l } }

omit [Field K] in
theorem installed_extra_other_owner1521
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (s : Finset (Sigma (fun u => Q u ⊕ T u)))
    (y : s→I₀→K) (z : s→J₀→K) (u : G)
    (h : ∀ l:s,l.val.1≠u) :
    (A.installExtraYZ1521 s y z).donor u = A.donor u := by
  have hy : ((A.installExtraYZ1521 s y z).donor u).y = (A.donor u).y := by
    funext l
    rcases l with (b|q)
    · rfl
    · have hn : (⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∉s := fun hm => h ⟨⟨u,q⟩,hm⟩ rfl
      simp [X2RawReceiver0134.installExtraYZ1521,hn]
  have hz : ((A.installExtraYZ1521 s y z).donor u).z = (A.donor u).z := by
    funext l
    rcases l with (b|q)
    · rfl
    · have hn : (⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∉s := fun hm => h ⟨⟨u,q⟩,hm⟩ rfl
      simp [X2RawReceiver0134.installExtraYZ1521,hn]
  cases hA : A.donor u
  simp [X2RawReceiver0134.installExtraYZ1521,hA] at hy hz ⊢
  exact ⟨hy,hz⟩

variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]

/-- Replace only unused extra ordinary marks on the literal native
record. Primary i regular extras are allowed, but i stars are protected. The exceptional secondary owner j is forbidden, since
all its outgoing routine marks already occur in H0. The two removed
owners are forbidden, protecting both native normalizers. -/
theorem native_install_extra_record1521
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ)
    (s : Finset (Sigma (fun u => Q u ⊕ T u))) (yr : s→I₀→K) (y : s→I→K) (z : s→J→K)
    (hg : ∀ l : s,l.val.1≠g) (hp : ∀ l : s,l.val.1≠p)
    (hY : ∀ l, actualNormalizedQuot0203 SY (nativeYMarked0203 A g) h.yTop (yr l)=y l) :
    let R := normalizedPhysicalRow0203 A g p SY SZ h
    let A' := A.installExtraYZ1521 s yr (fun l => SZ.symm (0,z l))
    ∃ h' : NativePivotGuard0203 A' g p SY SZ,
      normalizedPhysicalRow0203 A' g p SY SZ h' = R.installExtraYZ1521 s y z := by
  intro R A'
  let zz : s→J₀→K := fun l => SZ.symm (0,z l)
  have hdg := installed_extra_other_owner1521 A s yr zz g hg
  have hdp := installed_extra_other_owner1521 A s yr zz p hp
  have hYa : nativeYMarked0203 A' g = nativeYMarked0203 A g := by
    unfold nativeYMarked0203 A'
    rw [hdg]
  have hZa : nativeZUsed0203 A' g p = nativeZUsed0203 A g p := by
    unfold nativeZUsed0203 A'
    rw [hdg,hdp]
  have h' : NativePivotGuard0203 A' g p SY SZ :=
    ⟨hYa.symm ▸ h.yTop,hZa.symm ▸ h.zTop,h.slopeDistinct,h.anchorOffBasic,h.anchorOffStar⟩
  have hYP : actualNormalizedQuot0203 SY (nativeYMarked0203 A' g) h'.yTop =
      actualNormalizedQuot0203 SY (nativeYMarked0203 A g) h.yTop := by
    have f (L L' : (Site0203 B Q T g→K) →ₗ[K] (I₀→K)) (e : L=L')
        (hL : Function.Bijective (frameTop0203 SY L))
        (hL' : Function.Bijective (frameTop0203 SY L')) :
        actualNormalizedQuot0203 SY L hL = actualNormalizedQuot0203 SY L' hL' := by
      subst L'
      rfl
    exact f _ _ hYa h'.yTop h.yTop
  have hZP : actualNormalizedQuot0203 SZ (nativeZUsed0203 A' g p) h'.zTop =
      actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) h.zTop := by
    have f (L L' : ((Site0203 B Q T g⊕Site0203 B Q T p)→K) →ₗ[K] (J₀→K)) (e : L=L')
        (hL : Function.Bijective (frameTop0203 SZ L))
        (hL' : Function.Bijective (frameTop0203 SZ L')) :
        actualNormalizedQuot0203 SZ L hL = actualNormalizedQuot0203 SZ L' hL' := by
      subst L'
      rfl
    exact f _ _ hZa h'.zTop h.zTop
  have hZo (l : s) : actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) h.zTop (zz l) = z l := by
    unfold actualNormalizedQuot0203 zz
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,SZ.apply_symm_apply]
    simp
  refine ⟨h',?_⟩
  unfold R normalizedPhysicalRow0203
  rw [hYP,hZP]
  simp only [A',X2RawReceiver0134.installExtraYZ1521,LiteralDonor0134.project,Function.comp_apply]
  congr 1
  funext u
  congr 1
  · funext l
    rcases l with (b|e)
    · rfl
    · by_cases hm : (⟨u,e⟩ : Sigma (fun u => Q u⊕T u))∈s
      · simpa only [Function.comp_apply,dif_pos hm] using hY ⟨⟨u,e⟩,hm⟩
      · simp only [Function.comp_apply,dif_neg hm]
  · funext l
    rcases l with (b|e)
    · rfl
    · by_cases hm : (⟨u,e⟩ : Sigma (fun u => Q u⊕T u))∈s
      · simpa only [Function.comp_apply,dif_pos hm,zz] using hZo ⟨⟨u,e⟩,hm⟩
      · simp only [Function.comp_apply,dif_neg hm]

#print axioms native_install_extra_record1521
end
end RectangularH3.X2
