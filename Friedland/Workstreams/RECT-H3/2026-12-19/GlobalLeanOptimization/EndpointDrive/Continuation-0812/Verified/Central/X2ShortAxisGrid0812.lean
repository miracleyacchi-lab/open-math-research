import X2ShortTopKernel0812
import X2ShortPolynomialFamily0812
import X2ShortTableRead0812
import ContactOpen
namespace RectangularH3.X2
noncomputable section
open Matrix MvPolynomial G29OneTarget Module Submodule RectangularH3.Contact
open scoped BigOperators
variable {a b c r : ℕ}
variable {B Q T W WP WC I J : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [∀g,Fintype (I g)] [∀g,Fintype (J g)]
local notation "F" => Site0203 B Q T
local notation "Raw" => X2RawReceiver0134 ℂ (Fin a) (Fin b) (Fin c) B Q T W WP WC
local notation "Top" => ShortTopMark0812 B Q T b c
local notation "Row" => (Σg,I g×J g)
local notation "Col[" i "," j "," s "," se "]" =>
  (Σg,FullE0711 (W:=W) (WP:=WP) (WC:=WC) i j s se g)

/-- Conditional physical exit from the actual fixed-η table. The only
inputs are the original raw marks, actual two-factor quotient kernels
and surjectivity, parent pair span, actual compensation and fixed-η
table minor, and restored slopes. This does not assume full tangent
surjectivity or a static top kernel at perturbed parameters. -/
theorem short_grid_of_actual_axis0812 (R : Raw) (e : Fin r ≃ Σu,F u)
    (P : ∀g,(Fin b→ℂ)→ₗ[ℂ](I g→ℂ))
    (Z : ∀g,(Fin c→ℂ)→ₗ[ℂ](J g→ℂ))
    (next prev outA outB : Fin a→Fin a)
    (hNext : ∀g,next (prev g)=g)
    (hP : ∀g, Function.Surjective (P g)) (hZ : ∀g, Function.Surjective (Z g))
    (hPY : ∀g,(P g).ker=span ℂ (Set.range (R.donor g).y))
    (hZZ : ∀g,(Z g).ker=span ℂ (Set.range (Sum.elim (R.donor g).z (R.donor (prev g)).z)))
    (hSpan : ∀g,span ℂ (Set.range (Sum.elim (R.donor g).y (R.donor (prev g)).y))=⊤)
    (i j : Fin a→Fin a) (s : Fin a→Finset (rawBasic0134 (B:=B)))
    (se : Fin a→Finset (Σu,Q u⊕T u))
    (shift : ∀u,F u→ℂ)
    (v : ∀l : Col[i,j,s,se],F (next (fullTableMenu0711 R i j s se l).owner)→ℂ)
    (hCancel : ∀ l k,
      let m := fullTableMenu0711 R i j s se l
      (∑ q,m.coeff q*(R.donor m.owner).y (.inl q) k)+
      (∑ q,v l q*(R.donor (next m.owner)).y q k)=0)
    (η : ℂ) (hη : η≠0)
    (hσ : ∀u,Function.Injective (fun h:F u=>((shortCollapsedRaw0711 R).donor u).slope h + η*shift u h))
    (pick : Row↪Col[i,j,s,se])
    (hAxis : Function.Surjective ((shortFullActualL0711 R P Z next outA outB shift i j s se v
      (Function.update 0 0 η)).submatrix id pick).mulVec) :
    GridSpan a b c r := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  let σ (u : Fin a) (h : F u) := ((shortCollapsedRaw0711 R).donor u).slope h + η*shift u h
  let m := fullTableMenu0711 R i j s se
  let L := shortFullActualL0711 R P Z next outA outB shift i j s se v (Function.update 0 0 η)
  let M : Matrix (TensorIndex a b c) (Top⊕Col[i,j,s,se]) (MvPolynomial (Fin 2) ℂ) :=
    fun p l=> l.elim (fun k=>shortTopPoly0812 R next outA outB σ η k p)
      (fun l=>shortResidualPoly0812 R next outA outB σ η l.1 (m l).owner (m l).kind
        (m l).mark (m l).coeff (v l) p)
  let S := span ℂ (Set.range (M.map (eval 0)).col)
  have hTop : span ℂ (Set.range (shortTopColumn0812 R next outA outB σ η 0 0 : Top→_)) ≤ S := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply subset_span
    refine ⟨.inl k,?_⟩
    funext p
    exact short_top_poly_read0812 R next outA outB σ η k 0 p
  have hKer : (shortProjection0812 P Z).ker ≤ S :=
    (short_top_kernel0812 R next prev outA outB σ η hNext P Z hP hZ hPY hZZ hSpan).trans hTop
  have hCol (l : Col[i,j,s,se]) : shortProjection0812 P Z ((M.map (eval 0)).col (.inr l)) = L.col l := by
    have hr : (M.map (eval 0)).col (.inr l) =
        shortPhysicalColumn0812 R next outA outB σ η 0 0 l.1 (m l).owner
          (m l).kind (m l).mark (m l).coeff (v l) := by
      funext p
      exact short_residual_poly_read0812 R next outA outB σ η l.1 (m l).owner
          (m l).kind (m l).mark (m l).coeff (v l) 0 p
    rw [hr]
    funext p
    have hh := short_table_physical_read0812 R e P Z next outA outB shift i j s se v
      (Function.update (0 : Fin 3→ℂ) 0 η) (by simpa using hη) p l
    have h0 : Function.update (0 : Fin 3→ℂ) 0 η 0=η := by simp
    have h1 : Function.update (0 : Fin 3→ℂ) 0 η 1=0 := by simp
    have h2 : Function.update (0 : Fin 3→ℂ) 0 η 2=0 := by simp
    simpa only [h0,h1,h2,σ,m,L,Matrix.col_apply] using hh
  have hLift (f : Row→ℂ) : ∃ z∈S, shortProjection0812 P Z z=f := by
    obtain ⟨q,hq⟩ := hAxis f
    let z := ∑ k : Row,q k • (M.map (eval 0)).col (.inr (pick k))
    refine ⟨z,S.sum_mem (fun k _=>S.smul_mem (q k) (subset_span ⟨_,rfl⟩)),?_⟩
    funext p
    simp only [z,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hCol,Matrix.col_apply]
    have hh := congrFun hq p
    change (∑ k,L p (pick k)*q k)=f p at hh
    rw [←hh]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hS : S=⊤ := by
    apply top_unique
    intro f _
    obtain ⟨z,hz,he⟩ := hLift (shortProjection0812 P Z f)
    have hk : f-z∈(shortProjection0812 P Z).ker := by
      rw [LinearMap.mem_ker,map_sub,he,sub_self]
    have hf := S.add_mem (hKer hk) hz
    rwa [sub_add_cancel] at hf
  have hM0 : Function.Surjective (M.map (eval 0)).mulVec := by
    change Function.Surjective (M.map (eval 0)).mulVecLin
    rw [←LinearMap.range_eq_top,Matrix.range_mulVecLin]
    exact hS
  have hG := generic_surjective M ⟨0,hM0⟩
  have hN : Generic (fun t : Fin 2→ℂ=>t 0≠0 ∧ t 1≠0) :=
    ⟨X 0*X 1,mul_ne_zero (X_ne_zero _) (X_ne_zero _),
      fun t h=>by rw [map_mul,eval_X,eval_X] at h; exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩⟩
  obtain ⟨t,hM,ht,hρ⟩ := (hG.and hN).nonempty
  let x := shortSiteX0812 R e next outA outB σ η (t 0) (t 1)
  let y := shortSiteY0812 R e
  let z := shortSiteZ0812 R e
  let S' := LinearMap.range (tangentMatrix x y z).mulVecLin
  have hAll : span ℂ (Set.range (M.map (eval t)).col) ≤ S' := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    cases k with
    | inl k =>
      have he : (M.map (eval t)).col (.inl k) =
          shortTopColumn0812 R next outA outB σ η (t 0) (t 1) k := by
        funext p
        exact short_top_poly_read0812 R next outA outB σ η k t p
      rw [he]
      exact short_top_column_mem0812 R e next outA outB σ η (t 0) (t 1) hη ht hρ hσ k
    | inr l =>
      have he : (M.map (eval t)).col (.inr l) =
          shortPhysicalColumn0812 R next outA outB σ η (t 0) (t 1) l.1 (m l).owner
            (m l).kind (m l).mark (m l).coeff (v l) := by
        funext p
        exact short_residual_poly_read0812 R next outA outB σ η l.1 (m l).owner
          (m l).kind (m l).mark (m l).coeff (v l) t p
      rw [he]
      exact short_physical_column_mem0812 R e next outA outB σ η (t 0) (t 1) hη ht hρ hσ
        l.1 (m l).owner (m l).kind (m l).mark (m l).coeff (v l) (hCancel l)
  change Function.Surjective (M.map (eval t)).mulVecLin at hM
  rw [←LinearMap.range_eq_top,Matrix.range_mulVecLin] at hM
  rw [hM] at hAll
  apply grid_of_complex (complexSpan_of_tangent_matrix x y z _)
  change Function.Surjective (tangentMatrix x y z).mulVecLin
  exact LinearMap.range_eq_top.mp (top_unique hAll)
#print axioms short_grid_of_actual_axis0812
end
end RectangularH3.X2
