import X2ShortFixedEtaAxis0711
import X2ShortActualRowTable0411
import X2ShortFullMenuGuards0711
import X2ShortMenuCompensators0711
import X2ShortCollapseGuard0711
import X2ShortSlopeGuard1818
namespace RectangularH3.X2
open Matrix Module Submodule MvPolynomial LinearMap RectangularH3.X1
open scoped BigOperators
variable {G I₀ J₀ : Type} [Fintype G] [DecidableEq G]
variable {B Q T W WP WC I J : G→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
 [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
 [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
 [∀u,Fintype (I u)] [∀u,Fintype (J u)]
 [∀u,DecidableEq (I u)] [∀u,DecidableEq (J u)]
local notation "K" => ℂ
local notation "F" => Site0203 B Q T
local notation "Marks[" i "," j "]" => coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j
local notation "RR" => X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC
local notation "Row" => (Σg,I g×J g)

abbrev FullE0711 (i j : G→G) (s : G→Finset (rawBasic0134 (B:=B)))
    (se : G→Finset (Σu,Q u⊕T u)) (g : G) := (Marks[i g,j g]⊕s g)⊕se g
local notation "Col[" i "," j "," s "," se "]" => (Σg,FullE0711 (W:=W) (WP:=WP) (WC:=WC) i j s se g)

noncomputable def fullTableMenu0711 (R : RR) (i j : G→G) (s : G→Finset (rawBasic0134 (B:=B)))
    (se : G→Finset (Σu,Q u⊕T u)) (c : Col[i,j,s,se]) :=
  shortFullMenu0711 R (i c.1) (j c.1) (s c.1) (se c.1) c.2

/-- The actual physical (54) table, retaining the original label, donor,
two outgoing targets and next-owner compensator on every column. -/
noncomputable def shortFullActualL0711 (Rorig : RR)
    (P : ∀g,(I₀→K)→ₗ[K](I g→K)) (Z : ∀g,(J₀→K)→ₗ[K](J g→K))
    (next outA outB : G→G) (shift : ∀u,F u→K)
    (i j : G→G) (s : G→Finset (rawBasic0134 (B:=B)))
    (se : G→Finset (Σu,Q u⊕T u))
    (v : ∀c : Col[i,j,s,se],F (next (fullTableMenu0711 Rorig i j s se c).owner)→K) :
    (Fin 3→K)→Matrix Row (Col[i,j,s,se]) K :=
    let R := shortCollapsedRaw0711 Rorig
    let menu := fullTableMenu0711 Rorig i j s se
    let src := fun c=> (menu c).owner
    let kind := fun c=> (menu c).kind
    let mark := fun c=> (menu c).mark
    let w := fun c=> (menu c).coeff
    let D (g : G) (c : Col[i,j,s,se]) := (R.donor (src c)).project (P g) (Z g)
    let a (g : G) (c : Col[i,j,s,se]) : K := if g=outA (src c) then 1 else 0
    let b (g : G) (c : Col[i,j,s,se]) : K := if g=outB (src c) then 1 else 0
    let Corr (g : G) (c : Col[i,j,s,se]) (ij : I g×J g) : MvPolynomial (Fin 3) K :=
      ∑ l : F (next (src c)),
        (X 0*X 2*(C ((R.donor (next (src c))).slope l) + X 0*C (shift _ l)) *
          C (if g=next (next (src c)) then 1 else 0) +
         X 0*X 2*X 1*C ((R.donor (next (src c))).speed l *
          (if g=outA (next (src c)) then 1 else 0)) +
         X 2*X 1*C (l.elim (fun _=>0) (fun _=>1) *
          (if g=outB (next (src c)) then 1 else 0))) *
        C (v c l * P g ((R.donor (next (src c))).y l) ij.1 *
          Z g ((R.donor (src c)).z (mark c)) ij.2)
    let ν (t : Fin 3→K) (c : Col[i,j,s,se]) (l : F (src c)) :=
      (R.donor (src c)).slope l+t 0*shift _ l
    let vb (t : Fin 3→K) (c : Col[i,j,s,se]) : K := (mark c).elim (fun _=>0) (fun _=>(t 0)⁻¹)
    let LA (t : Fin 3→K) (g : G) (c : Col[i,j,s,se]) :=
      primaryDifference0134 {D g c with slope := ν t c} (mark c) (w c)
    let LB (t : Fin 3→K) (g : G) (c : Col[i,j,s,se]) (ij : I g×J g) :=
      -(vb t c * (∑ l,w c l*(ν t c (.inl l)-ν t c (mark c))⁻¹*(D g c).y (.inl l) ij.1)) *
        (D g c).z (mark c) ij.2
    let lead (g : G) (c : Col[i,j,s,se]) (ij : I g×J g) :=
      if kind c=0 then ordinary0134 (D g c) (mark c) ij
      else if kind c=1 then primaryDifference0134 (D g c) (mark c) (w c) ij
      else -(∑ l,w c l*((D g c).slope (.inl l)-(D g c).slope (mark c))⁻¹ *
        (D g c).y (.inl l) ij.1)*(D g c).z (mark c) ij.2
    let L : (Fin 3→K)→Matrix Row Col[i,j,s,se] K := fun t p c =>
      if kind c=0 then (if p.1=c.1 then lead p.1 c p.2 else 0)
      else if kind c=1 then
        a p.1 c*LA t p.1 c p.2+b p.1 c*LB t p.1 c p.2+eval t (Corr p.1 c p.2)
      else t 0*(a p.1 c*LA t p.1 c p.2+b p.1 c*LB t p.1 c p.2+eval t (Corr p.1 c p.2))
    L

/-- Actual full literal local banks and original next/Out incidence are
consumed here; no separate hDiag/hOff/hRead or arbitrary local matrix
surjectivity is assumed. The guard survives in the very same d used by
the global determinant. The remaining tangent lift is a separate final
step on these exact columns. -/
theorem short_full_actual_table0711
    (R : RR)
    (P : ∀g,(I₀→K)→ₗ[K](I g→K)) (Z : ∀g,(J₀→K)→ₗ[K](J g→K))
    (next outA outB : G→G) (i j : G→G)
    (hA : ∀g,outA (i g)=g) (hB : ∀g,outB (j g)=g)
    (s : G→Finset (rawBasic0134 (B:=B))) (se : G→Finset (Σu,Q u⊕T u))
    {V : G→Type} (Pnext : ∀u,(I₀→K)→ₗ[K](V u→K))
    (hNext : ∀u,(Pnext u).ker=(nativeFullY0203 (R.donor (next u))).range)
    (hK : NativeKernelCondition0203 R Pnext)
    (hWP : ∀u l,R.wp u l ∈ span K (Set.range (R.w u)))
    (hWC : ∀u l,R.wc u l ∈ span K (Set.range (R.w u)))
    (hSlope : ∀u,Function.Injective (R.donor u).slope)
    (hZero : ∀u l, (R.donor u).slope (.inl l)≠R.anchor u)
    (hStar : ∀u l, (R.donor u).slope (.inr (.inr l))≠R.anchor u)
    (hKillStar : ∀u (t:T u) (w:WP u) (k:I (outB u)),
      (∑ l,R.wp u w l*((R.donor u).slope (.inl l)-(R.donor u).slope (.inr (.inr t)))⁻¹ *
        P (outB u) ((R.donor u).y (.inl l)) k)=0) :
    let Rproj (g : G) : X2RawReceiver0134 K G (I g) (J g) B Q T W WP WC :=
      ⟨fun u=>(R.donor u).project (P g) (Z g),R.w,R.wp,R.wc,R.anchor⟩
    (∀g,span K (Set.range (nativeFixedBasicMat0534 (Rproj g) (i g) (j g) (s g)).col) ⊔
      span K (Set.range (fun l : se g=>ordinary0134 ((Rproj g).donor l.val.1) (.inr l.val.2)))=⊤) →
    ∃ shift : ∀u,F u→K,
      ∃ v : ∀ c : Col[i,j,s,se],F (next (fullTableMenu0711 R i j s se c).owner)→K,
      let menu := fullTableMenu0711 R i j s se
      (∀ c k,(∑ l,(menu c).coeff l*(R.donor (menu c).owner).y (.inl l) k) +
        (∑ l,v c l*(R.donor (next (menu c).owner)).y l k)=0) ∧
      ∃ d : MvPolynomial (Fin 3) K, ∃ M : Matrix Row Row (MvPolynomial (Fin 3) K),
      ∃ pick : Row ↪ Col[i,j,s,se],
      eval 0 (d*M.det)≠0 ∧
      (∀ t,t 0≠0→eval t d≠0→M.map (eval t)=eval t d •
        (shortFullActualL0711 R P Z next outA outB shift i j s se v t).submatrix _root_.id pick) ∧
      (∀ t,t 0≠0→eval t d≠0→∀u,Function.Injective (fun h:F u=>
        ((shortCollapsedRaw0711 R).donor u).slope h+t 0*shift u h)) ∧
      (∃ η : K, η≠0 ∧
        let t : Fin 3→K := Function.update 0 0 η
        eval t d≠0 ∧
        Function.Surjective ((shortFullActualL0711 R P Z next outA outB shift i j s se v t).submatrix _root_.id pick).mulVec) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro Rproj hFull
  obtain ⟨shift,hBasic,hMarked,hSepBasic,hSep⟩ := short_collapse_guard0711 R hSlope hZero hStar
  let R₀ := shortCollapsedRaw0711 R
  have hComp (g : G) := short_full_menu_compensators0711 R next Pnext hNext hK hWP hWC (i g) (j g) (s g) (se g)
  choose v hv using hComp
  let vv (c : Col[i,j,s,se]) := v c.1 c.2
  let menu := fullTableMenu0711 R i j s se
  have hCancel (c : Col[i,j,s,se]) (k : I₀) :
      (∑ l,(menu c).coeff l*(R.donor (menu c).owner).y (.inl l) k) +
        (∑ l,vv c l*(R.donor (next (menu c).owner)).y l k)=0 := hv c.1 c.2 k
  have hg (c : Col[i,j,s,se]) := short_full_menu_typed_guards0711 R P outA outB shift hBasic hMarked hKillStar
    c.1 (i c.1) (j c.1) (hA c.1) (hB c.1) (s c.1) (se c.1) c.2
  let q (g : G) (i j : F g) : MvPolynomial (Fin 3) K := if (R₀.donor g).slope i=(R₀.donor g).slope j then
      C (shift g i-shift g j) else C ((R₀.donor g).slope i-(R₀.donor g).slope j)+X 0*C (shift g i-shift g j)
  let dGuard := ∏ g,∏ i,∏ j ∈ Finset.univ.erase i,q g i j
  have hGuard : eval 0 dGuard≠0 ∧
      ∀ t,t 0≠0→eval t dGuard≠0→∀u,Function.Injective (fun h:F u=>(R₀.donor u).slope h+t 0*shift u h) :=
    short_all_slope_guard1818 (fun u=>(R₀.donor u).slope) shift hSep
  have hLocal (g : G) := short_full_menu_lead_injective0711 (Rproj g) (i g) (j g) (s g) (se g) (hFull g)
  obtain ⟨d,M,pick,h0,hRead,hGuardRead⟩ :=
    short_actual_row_table0411 R₀ P Z next outA outB shift
      (fun c : Col[i,j,s,se]=>(menu c).owner) (fun c=>(menu c).kind) (fun c=>(menu c).mark)
      (fun c=>(menu c).coeff) vv hBasic
      (fun c l hne=>hSepBasic (menu c).owner l (menu c).mark hne)
      (fun c=> (hg c).1) (fun c=> (hg c).2.1)
      (fun c=> (hg c).2.2.1) (fun c=> (hg c).2.2.2.1)
      (fun c=> (hg c).2.2.2.2) dGuard hGuard.1 hLocal
  refine ⟨shift,vv,hCancel,d,M,pick,h0,hRead,?_,?_⟩
  · intro t ht hd
    exact hGuard.2 t ht (hGuardRead t hd)
  · exact short_fixed_eta_axis0711 M d (shortFullActualL0711 R P Z next outA outB shift i j s se vv) pick h0 hRead
#print axioms short_full_actual_table0711
end RectangularH3.X2
