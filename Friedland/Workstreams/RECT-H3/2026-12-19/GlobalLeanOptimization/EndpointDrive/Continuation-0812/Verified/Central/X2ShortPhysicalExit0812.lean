import X2ShortAxisGrid0812
namespace RectangularH3.X2
noncomputable section
open Matrix Module Submodule MvPolynomial
open scoped BigOperators
variable {a b c r : ℕ}
variable {B Q T W WP WC I J : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [∀g,Fintype (I g)] [∀g,Fintype (J g)]
local notation "F" => Site0203 B Q T
local notation "Raw" => X2RawReceiver0134 ℂ (Fin a) (Fin b) (Fin c) B Q T W WP WC

/-- Exact conditional physical exit for the native simultaneous short
receiver table. The all-g full Hall/physical span remains a genuine
input, not a conclusion from covered-only receivers. Actual normalized
pivot guards supply all quotient kernel/surjectivity inputs; no new
quotient spaces or marked configurations are selected. -/
theorem short_grid_of_native_all_full0812 (R : Raw) (e : Fin r ≃ Σg,F g) (ha : 0<a)
    (next prev outA outB : Fin a→Fin a) (i j : Fin a→Fin a)
    (hPrev : ∀g,next (prev g)=g)
    (hA : ∀g,outA (i g)=g) (hB : ∀g,outB (j g)=g)
    (SY : ∀g,YTopSplit0203 ℂ B Q T g (Fin b) (I g))
    (SZ : ∀g,ZTopSplit0203 ℂ B Q T g (prev g) (Fin c) (J g))
    (hp : ∀g,NativePivotGuard0203 R g (prev g) (SY g) (SZ g))
    (hSpan : ∀g,span ℂ (Set.range (Sum.elim (R.donor g).y (R.donor (prev g)).y))=⊤)
    (s : Fin a→Finset (rawBasic0134 (B:=B))) (se : Fin a→Finset (Σu,Q u⊕T u))
    {V : Fin a→Type} (Pnext : ∀u,(Fin b→ℂ)→ₗ[ℂ](V u→ℂ))
    (hNext : ∀u,(Pnext u).ker=(nativeFullY0203 (R.donor (next u))).range)
    (hK : NativeKernelCondition0203 R Pnext)
    (hWP : ∀u l,R.wp u l∈span ℂ (Set.range (R.w u)))
    (hWC : ∀u l,R.wc u l∈span ℂ (Set.range (R.w u))) :
    let P (g : Fin a) := actualNormalizedQuot0203 (SY g) (nativeYMarked0203 R g) (hp g).yTop
    let _Z (g : Fin a) := actualNormalizedQuot0203 (SZ g) (nativeZUsed0203 R g (prev g)) (hp g).zTop
    (∀u (t:T u) (w:WP u) (k:I (outB u)),
      (∑ l,R.wp u w l*((R.donor u).slope (.inl l)-(R.donor u).slope (.inr (.inr t)))⁻¹ *
        P (outB u) ((R.donor u).y (.inl l)) k)=0) →
    (∀g, let A := normalizedPhysicalRow0203 R g (prev g) (SY g) (SZ g) (hp g)
      span ℂ (Set.range (nativeFixedBasicMat0534 A (i g) (j g) (s g)).col) ⊔
      span ℂ (Set.range (fun l : se g=>ordinary0134 (A.donor l.val.1) (.inr l.val.2)))=⊤) →
    GridSpan a b c r := by
  classical
  intro P Z hKill hFull
  let g₀ : Fin a := ⟨0,ha⟩
  have hGuard (g : Fin a) := normalized_row_native_quot_guard0203 R g (prev g) (SY g) (SZ g) (hp g)
  have hPY (g : Fin a) : (P g).ker=span ℂ (Set.range (R.donor g).y) := (hGuard g).kerY
  have hZZ (g : Fin a) : (Z g).ker=span ℂ (Set.range (Sum.elim (R.donor g).z (R.donor (prev g)).z)) := by
    rw [(hGuard g).kerZ,←Submodule.span_union]
    congr 1
    ext x
    constructor
    · rintro (⟨l,rfl⟩|⟨l,rfl⟩)
      · exact ⟨Sum.inl l,rfl⟩
      · exact ⟨Sum.inr l,rfl⟩
    · rintro ⟨l,rfl⟩
      cases l with
      | inl l=> exact Or.inl ⟨l,rfl⟩
      | inr l=> exact Or.inr ⟨l,rfl⟩
  obtain ⟨shift,v,hCancel,d,M,pick,hDet,hRead,hSlope,η,hη,hd,hAxis⟩ :=
    short_full_actual_table0711 R P Z next outA outB i j hA hB s se Pnext hNext hK hWP hWC
      (hp g₀).slopeDistinct (hp g₀).anchorOffBasic (hp g₀).anchorOffStar hKill hFull
  have he : (Function.update (0 : Fin 3→ℂ) 0 η) 0 = η := by simp
  have hσ (u : Fin a) : Function.Injective (fun h:F u=>((shortCollapsedRaw0711 R).donor u).slope h+η*shift u h) := by
    simpa only [he] using hSlope (Function.update (0 : Fin 3→ℂ) 0 η) (he.symm ▸ hη) hd u
  exact short_grid_of_actual_axis0812 R e P Z next prev outA outB hPrev
    (fun g=>(hGuard g).hP) (fun g=>(hGuard g).hQ) hPY hZZ hSpan i j s se shift v hCancel η hη hσ pick hAxis

#print axioms short_grid_of_native_all_full0812
end
end RectangularH3.X2
