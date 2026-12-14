import ChartDimensions
import PaperSplit

/- FreeFour -/
/-! Balanced paths in §4. Four unconstrained Kronecker products, using
the Fourier construction in the dense range and elementary embeddings. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
variable {x y w z : ℕ}

def four (U : Fin 4 → Fin x → Fin y → ℂ) (Q : Fin 4 → Fin w → Fin z → ℂ) :
    Matrix (Fin x × Fin w) (Fin y × Fin z) ℂ :=
  fun r p => ∑ k, U k r.1 p.1 * Q k r.2 p.2

def Free (x y w z : ℕ) : Prop :=
  ∃ (U : Fin 4 → Fin x → Fin y → ℂ) (Q : Fin 4 → Fin w → Fin z → ℂ),
    (four U Q).rank = min (y*z) (x*w)

theorem Free.flip (h : Free x y w z) : Free y x z w := by
  obtain ⟨U,Q,h⟩ := h
  refine ⟨fun k i j => U k j i,fun k i j => Q k j i,?_⟩
  change (four U Q).transpose.rank = _
  rw [rank_transpose,h,min_comm]

theorem Free.swap (h : Free x y w z) : Free w z x y := by
  obtain ⟨U,Q,h⟩ := h
  refine ⟨Q,U,?_⟩
  have hh : four Q U = (four U Q).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext r p
    simp [four,mul_comm]
  rw [hh,rank_submatrix,h,mul_comm z,mul_comm w]

theorem supply (f : Fin z → Fin 4 × Fin w) (g : Fin 4 → Fin y → Fin x)
    (hf : Function.Injective f)
    (hg : ∀ i i' : Fin y, ∀ j j' : Fin z,
      g (f j').1 i' = g (f j).1 i → (f j').1=(f j).1 ∧ i'=i) :
    Free x y w z := by
  let U := fun k (h : Fin x) i => if g k i=h then (1:ℂ) else 0
  let Q := fun k (u : Fin w) (j : Fin z) => if k=(f j).1 ∧ u=(f j).2 then (1:ℂ) else 0
  let r := fun p : Fin y × Fin z => (g (f p.2).1 p.1,(f p.2).2)
  have he : (four U Q).submatrix r _root_.id = 1 := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp only [submatrix_apply,r,id_eq,four,Q]
    rw [Fintype.sum_eq_single (f j').1]
    · simp only [U,one_apply]
      by_cases hl : g (f j').1 i' = g (f j).1 i
      · obtain ⟨hk,rfl⟩ := hg _ _ _ _ hl
        by_cases hu : (f j).2=(f j').2
        · have heq := hf (Prod.ext hk.symm hu)
          subst j';simp
        · have hne : j≠j' := by rintro rfl; contradiction
          simp [hu,hne]
      · have hne : (i,j) ≠ (i',j') := by rintro h; cases h; contradiction
        simp [hl,hne]
    · intro k hk
      simp [hk]
  refine ⟨U,Q,le_antisymm (le_min ?_ ?_) ?_⟩
  · simpa using rank_le_card_width (four U Q)
  · simpa using rank_le_card_height (four U Q)
  have hr := rank_submatrix_le (four U Q) r _root_.id
  rw [he,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hr
  exact (min_le_left _ _).trans hr

theorem supply_one (hy : y≤x) (hz : z≤w) : Free x y w z := by
  apply supply (fun j => (0,Fin.castLE hz j)) (fun _ i => Fin.castLE hy i)
  · intro j j' h
    exact Fin.ext (congrArg (fun p : Fin 4 × Fin w => p.2.val) h)
  · intro i i' _ _ h
    exact ⟨rfl,Fin.ext (congrArg (@Fin.val x) h)⟩

theorem supply_four (hy : 4*y≤x) (hz : z≤4*w) : Free x y w z := by
  apply supply (fun j => finProdFinEquiv.symm (Fin.castLE hz j))
    (fun k i => Fin.castLE hy (finProdFinEquiv (k,i)))
  · intro j j' h
    exact Fin.ext (congrArg (@Fin.val (4*w)) (finProdFinEquiv.symm.injective h))
  · intro i i' j j' h
    have e := finProdFinEquiv.injective (Fin.ext (congrArg (@Fin.val x) h) :
      finProdFinEquiv ((finProdFinEquiv.symm (Fin.castLE hz j') : Fin 4 × Fin w).1,i') =
      finProdFinEquiv ((finProdFinEquiv.symm (Fin.castLE hz j) : Fin 4 × Fin w).1,i))
    exact ⟨(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩

theorem fourier_four (hx : y≤x) (hw : w≤z) (hy : 0<y) (hp : 0<w)
    (hu : x≤3*y ∨ z≤3*w) : Free x y w z := by
  have h : realized z x y w 3 (min (y*z) (x*w)) := by
    apply full_rank hy hx hp hw
    rcases le_total (y*z) (x*w) with hl|hl
    · have hz : z≤3*w := by
        rcases hu with h|h
        · nlinarith
        · exact h
      left; exact ⟨hl,by omega⟩
    · have he : x≤3*y := by
        rcases hu with h|h
        · exact h
        · nlinarith
      right; exact ⟨hl,by omega⟩
  obtain ⟨l,m,v,E,H,_,_,_,_,_,_,_,_,hr⟩ := h
  refine ⟨fun k i j => l i ^ (E j).val * l i ^ k.val,
    fun k i j => m j ^ (H i).val * v j k.val,?_⟩
  rw [← hr]
  apply congrArg Matrix.rank
  ext r p
  simp only [four,K,poly,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => l r.1 ^ (E p.1).val * l r.1 ^ k * (m p.2 ^ (H r.2).val * v p.2 k)) 4]
  apply sum_congr rfl
  intro k _
  ring
#print axioms supply_four
#print axioms fourier_four
end
end ResearchVerification.Friedland.RectH2.Chain

/- FourReflect -/
/-! Castling with four products, §2(b). The kernel maps into the smaller
reflected kernel after applying the stacked right factor. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching Finset
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 6500
variable {x y w z d e : ℕ}

def col (k : Fin 4) (i : Fin y) : Fin (4*y) := finProdFinEquiv (k,i)

def primal (M : Matrix (Fin x) (Fin (4*y)) ℂ) (R : Matrix (Fin (4*w)) (Fin z) ℂ) :=
  four (fun k h i => M h (col k i)) (fun k f j => R (col k f) j)

def reflected (U : Matrix (Fin (4*y)) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin (4*w)) ℂ) :=
  four (fun k i a => U (col k i) a) (fun k b f => Q b (col k f))

def expandR (y : ℕ) (R : Matrix (Fin (4*w)) (Fin z) ℂ) :
    (Fin y × Fin z → ℂ) →ₗ[ℂ] (Fin (4*y) × Fin w → ℂ) where
  toFun X r := (R *ᵥ fun j => X ((finProdFinEquiv.symm r.1 : Fin 4 × Fin y).2,j))
      (col (finProdFinEquiv.symm r.1 : Fin 4 × Fin y).1 r.2)
  map_add' X Y := by funext r; simp [mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' a X := by
    funext r
    simp [mulVec,dotProduct,Finset.mul_sum,mul_left_comm]

theorem expand_apply (R : Matrix (Fin (4*w)) (Fin z) ℂ) (X : Fin y × Fin z → ℂ)
    (k : Fin 4) (i : Fin y) (f : Fin w) :
    expandR y R X (col k i,f)=(R *ᵥ fun j => X (i,j)) (col k f) := by
  simp only [expandR,col,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

theorem expand_inj (R : Matrix (Fin (4*w)) (Fin z) ℂ) (hr : R.rank=z) :
    Function.Injective (expandR y R) := by
  intro X Y h
  funext ⟨i,j⟩
  have hi := full_inj R (by simpa using hr)
  have he : R.mulVecLin (fun j => X (i,j))=R.mulVecLin (fun j => Y (i,j)) := by
    funext p
    obtain ⟨⟨k,f⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin w ≃ _).surjective p
    rw [mulVecLin_apply,mulVecLin_apply]
    exact (expand_apply R X k i f).symm.trans ((congrFun h (col k i,f)).trans (expand_apply R Y k i f))
  exact congrFun (hi he) j

theorem primal_act (M : Matrix (Fin x) (Fin (4*y)) ℂ) (R : Matrix (Fin (4*w)) (Fin z) ℂ)
    (X : Fin y × Fin z → ℂ) (h : Fin x) (f : Fin w) :
    (primal M R *ᵥ X) (h,f) = (M *ᵥ fun a => expandR y R X (a,f)) h := by
  conv => rhs; unfold mulVec dotProduct; rw [← Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin y ≃ _)]
  simp only [primal,four,mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul]
  conv => lhs; arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  rw [show finProdFinEquiv (k,i) = col k i from rfl,expand_apply]
  simp only [mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem reflect_act (U : Matrix (Fin (4*y)) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin (4*w)) ℂ)
    (Z : Fin d × Fin w → ℂ) (i : Fin y) (b : Fin e) :
    (reflected U Q *ᵥ Z) (i,b) =
      (Q *ᵥ fun a => up U Z (col (finProdFinEquiv.symm a : Fin 4 × Fin w).1 i,
        (finProdFinEquiv.symm a : Fin 4 × Fin w).2)) b := by
  conv => rhs; unfold mulVec dotProduct; rw [← Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin w ≃ _)]
  simp only [reflected,four,mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul,
    Equiv.symm_apply_apply,up,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  rw [sum_comm]
  conv => lhs; arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro a _
  unfold col
  ring

theorem castling (U : Matrix (Fin (4*y)) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin (4*w)) ℂ)
    (hu : U.rank=d) (hq : Q.rank=e)
    (hd : d+x=4*y) (he : e+z=4*w)
    (hk : (reflected U Q).rank=min (d*w) (y*e)) : Free x y w z := by
  obtain ⟨M,_,hm⟩ := exact_left U hu hd
  obtain ⟨R,hr,hrq⟩ := exact_right Q hq he
  let P := primal M R
  let S := reflected U Q
  have him : (ker P.mulVecLin).map (expandR y R) ≤ (ker S.mulVecLin).map (up U) := by
    rintro _ ⟨X,hX,rfl⟩
    change P *ᵥ X = 0 at hX
    have hl (f : Fin w) : (fun a => expandR y R X (a,f)) ∈ LinearMap.range U.mulVecLin := by
      rw [← hm,mem_ker,mulVecLin_apply]
      funext h
      rw [← primal_act];exact congrFun hX (h,f)
    choose Z hZ using hl
    let Y := fun p : Fin d × Fin w => Z p.2 p.1
    have hy : up U Y=expandR y R X := by
      funext r
      exact congrFun (hZ r.2) r.1
    refine ⟨Y,?_,hy⟩
    change S *ᵥ Y = 0
    funext ⟨i,b⟩
    unfold S
    rw [reflect_act,hy]
    have hh : R.mulVecLin (fun j => X (i,j)) ∈ ker Q.mulVecLin := by
      rw [← hrq]
      exact ⟨_,rfl⟩
    have hval :
        (fun a : Fin (4*w) => expandR y R X (col (finProdFinEquiv.symm a : Fin 4 × Fin w).1 i,
          (finProdFinEquiv.symm a : Fin 4 × Fin w).2)) = R.mulVecLin (fun j => X (i,j)) := by
      funext p
      obtain ⟨⟨k,f⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin w ≃ _).surjective p
      simp only [Equiv.symm_apply_apply,expand_apply,mulVecLin_apply]
      rfl
    rw [hval]
    exact congrFun (mem_ker.mp hh) b
  have hb := Submodule.finrank_mono him
  rw [map_dim _ (expand_inj R hr)] at hb
  have hl : finrank ℂ (ker P.mulVecLin) ≤ finrank ℂ (ker S.mulVecLin) :=
    hb.trans (Submodule.finrank_map_le _ _)
  have h₁ := finrank_range_add_finrank_ker P.mulVecLin
  have h₂ := finrank_range_add_finrank_ker S.mulVecLin
  simp only [← rank_range,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h₁ h₂
  have hp := rank_le_card_height P
  simp only [Fintype.card_prod,Fintype.card_fin] at hp
  have heq : y*z+y*e=x*w+d*w := by
    rw [← mul_add,← add_mul,add_comm z,add_comm x,hd,he];ring
  change S.rank = _ at hk
  refine ⟨fun k h i => M h (col k i),fun k f j => R (col k f) j,?_⟩
  change P.rank = _
  omega

#print axioms castling
end
end ResearchVerification.Friedland.RectH2.Chain

/- AllFour -/
/-! Balanced paths in §4. Four unconstrained Kronecker products, using
the Fourier construction in the dense range and elementary embeddings. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
variable {x y w z : ℕ}

theorem reflect_four {a b : ℕ} (ha : y+a=4*x) (hb : w+b=4*z)
    (hx : y≤x) (hw : w≤z) (hy : 0<y) (hp : 0<w)
    (hu : x≤3*y ∨ z≤3*w) : Free a x z b := by
  have h : realized z x y w 3 (min (y*z) (x*w)) := by
    apply full_rank hy hx hp hw
    rcases le_total (y*z) (x*w) with hl|hl
    · have hz : z≤3*w := by
        rcases hu with h|h
        · nlinarith
        · exact h
      left; exact ⟨hl,by omega⟩
    · have he : x≤3*y := by
        rcases hu with h|h
        · exact h
        · nlinarith
      right; exact ⟨hl,by omega⟩
  obtain ⟨l,m,v,E,H,_,_,_,_,hv,_,hl,hm,hr⟩ := h
  let U : Matrix (Fin (4*x)) (Fin y) ℂ := fun r j =>
    let p : Fin 4 × Fin x := finProdFinEquiv.symm r
    l p.2 ^ (E j).val * l p.2 ^ p.1.val
  let Q : Matrix (Fin w) (Fin (4*z)) ℂ := fun i r =>
    let p : Fin 4 × Fin z := finProdFinEquiv.symm r
    m p.2 ^ (H i).val * v p.2 p.1.val
  have hU : U.rank=y := by
    have h0 : U.submatrix (col 0 : Fin x → _) _root_.id =
        Matrix.of (fun i j => l i ^ (E j).val) := by
      ext i j
      rw [Matrix.submatrix_apply]
      simp only [id_eq,U,col,Equiv.symm_apply_apply,Fin.val_zero,pow_zero,mul_one,of_apply]
    have hh := rank_submatrix_le U (col 0 : Fin x → _) _root_.id
    rw [h0,hl] at hh
    exact le_antisymm (by simpa using rank_le_card_width U) hh
  have hQ : Q.rank=w := by
    have h3 : Q.submatrix _root_.id (col 3 : Fin z → _) =
        (Matrix.of (fun j i => m j ^ (H i).val)).transpose := by
      ext i j
      rw [Matrix.submatrix_apply]
      simp only [id_eq,Q,col,Equiv.symm_apply_apply,
        show (3 : Fin 4).val=3 from rfl,hv,mul_one,transpose_apply,of_apply]
    have hh := rank_submatrix_le Q _root_.id (col 3 : Fin z → _)
    rw [h3,rank_transpose,hm] at hh
    exact le_antisymm (by simpa using rank_le_card_height Q) hh
  apply castling U Q hU hQ ha hb
  rw [← hr]
  apply congrArg Matrix.rank
  ext r p
  simp only [reflected,four,U,Q,col,Equiv.symm_apply_apply,K,poly,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => l r.1 ^ (E p.1).val * l r.1 ^ k * (m p.2 ^ (H r.2).val * v p.2 k)) 4]
  apply sum_congr rfl
  intro k _
  ring

theorem increasing (hy : 0<y) (hw : 0<w) (hl : y≤x) (hr : w≤z)
    (h : ¬ (11*y<3*x ∧ 11*w<3*z)) : Free x y w z := by
  by_cases hb : x≤3*y ∨ z≤3*w
  · exact fourier_four hl hr hy hw hb
  by_cases hu : 4*y≤x
  · exact supply_four hu (by omega)
  by_cases hv : 4*w≤z
  · exact (supply_four hv (show x≤4*y by omega)).swap.flip
  exact reflect_four (y:=4*y-x) (w:=4*w-z) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem balanced_four (hx : 0<x) (hy : 0<y) (hw : 0<w) (hz : 0<z)
    (h : ¬ Aspect x y z w) : Free x y w z := by
  unfold Aspect at h
  rcases le_total y x with h₁|h₁ <;> rcases le_total w z with h₂|h₂
  · exact increasing hy hw h₁ h₂ (fun he => h (.inl he))
  · exact supply_one h₁ h₂
  · exact (supply_one h₁ h₂).flip
  · exact (increasing hx hz h₁ h₂ (fun he => h (.inr he))).flip
#print axioms reflect_four
#print axioms balanced_four
end
end ResearchVerification.Friedland.RectH2.Chain

/- BalancedChart -/
/-! Put the free tensor into the *actual* balanced secondary table.
The four slots are available even at the endpoint t=3. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching Finset
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 6500
variable {x y w z t : ℕ}

def cf (u : Fin 4 → ℂ) (j : ℕ) : ℂ := if h : j<4 then u ⟨j,h⟩ else 0

def vf (t : ℕ) (v : Fin 4 → ℂ) (j : ℕ) : ℂ := if j≤t then cf v (t-j) else 0

theorem place_four (ht : 3≤t) (u v : Fin 4 → ℂ) :
    anti t (cf u) (vf t v)=∑ k,u k*v k := by
  unfold anti
  have hs : Finset.range 4 ⊆ Finset.range (t+1) := range_mono (by omega)
  rw [← Finset.sum_subset hs (f:=fun i => cf u i * vf t v (t-i)) (by
    intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [cf,hi])]
  rw [← Fin.sum_univ_eq_sum_range (fun i => cf u i * vf t v (t-i)) 4]
  apply sum_congr rfl
  intro k _
  have he : t-(t-k.val)=k.val := by omega
  simp [vf,he,cf]

def leftFour (U : Fin 4 → Fin x → Fin y → ℂ) :
    Narrow x y → Narrow x y → ℕ → ℂ
  | .inr i, .inl h => cf (fun k => U k h i)
  | _,_ => 0

def rightFour (t : ℕ) (Q : Fin 4 → Fin w → Fin z → ℂ) :
    Narrow z w → Narrow z w → ℕ → ℂ
  | .inl j, .inr f => vf t (fun k => Q k f j)
  | _,_ => 0

def getFour (t : ℕ) (r : Fin x × Fin w) :
    Gets (highS x y t) (highS z w t) :=
  ⟨.inl r.1,.inr r.2,0,by simp [highS]⟩

def giveFour (t : ℕ) (p : Fin y × Fin z) :
    Gives (highS x y t) (highS z w t) t :=
  ⟨(.inr p.1,.inl p.2),rfl,rfl⟩

theorem free_table (ht : 3≤t) (h : Free x y w z) :
    GoodTable (highS x y t) (highS z w t) t := by
  obtain ⟨U,Q,hr⟩ := h
  have hv : ∀ i j a, highS z w t j<a → rightFour t Q i j a=0 := by
    rintro (i|i) (j|j) a ha <;> simp [highS] at ha <;> simp [rightFour,vf,not_le.mpr ha]
  let A := antiTable (highS x y t) (highS z w t) t (leftFour U) (rightFour t Q)
  have hh : A.submatrix (getFour t) (giveFour t) = four U Q := by
    ext r p
    rw [Matrix.submatrix_apply]
    change anti t (cf (fun k => U k r.1 p.1)) (vf t (fun k => Q k r.2 p.2)) = _
    exact place_four ht _ _
  have h₀ := Matrix.rank_submatrix_le A (getFour t) (giveFour t)
  rw [hh,hr] at h₀
  refine ⟨leftFour U,rightFour t Q,hv,le_antisymm (table_upper _ _ _ _ _ hv) ?_⟩
  have hk : (∑ a : Narrow x y,∑ i : Narrow z w,(highS z w t i-highS x y t a))=y*z := by
    simp [Fintype.sum_sum_type,highS,Narrow]
  have hc : (∑ a : Narrow x y,∑ i : Narrow z w,(highS x y t a-highS z w t i))=x*w := by
    simp [Fintype.sum_sum_type,highS,Narrow]
  rw [hk,hc]
  exact h₀

theorem balanced_positive (A G B D x y z w t : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=t*(z+w)+z) (ht : 3≤t)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (hc : 5*A+2*G-(4*B+D)≥A-G) : AtSize A G B D := by
  by_cases H : Aspect x y z w
  · exact skew_at _ _ _ _ _ _ _ _ _ hA hG hB hD ht hx hy hz hw hc H
  have h := free_table ht (balanced_four hx hy hw hz H)
  obtain ⟨hg,ha⟩ := even_sizes x y t
  obtain ⟨hd,hb⟩ := even_sizes z w t
  rw [← hG] at hg ha
  rw [← hD] at hd hb
  rw [← hA] at ha
  rw [← hB] at hb
  refine ⟨Narrow x y,Narrow z w,inferInstance,inferInstance,inferInstance,inferInstance,
    highS x y t,highS z w t,t,ha,hg,hb,hd,?_⟩
  refine h.all_shared ?_ A G B D ha hg hb hd hc (by omega)
  rintro (a|a) <;> simp [highS] <;> omega

theorem all_dimensions (A G B D : ℕ) (hA : G<A) (hB : D<B)
    (h₃ : 3*(A-G)≤G) (hc : 5*A+2*G-(4*B+D)≥A-G) :
    AtSize A G B D := by
  let a := A-G
  let c := B-D
  let t := G/a
  let u := D/c
  let x := G%a
  let z := D%c
  have hx : x<a := Nat.mod_lt _ (by unfold a;omega)
  have hz : z<c := Nat.mod_lt _ (by unfold c;omega)
  have ht : 3≤t := (Nat.le_div_iff_mul_le (by unfold a;omega)).mpr h₃
  have ax : x+(a-x)=a := by omega
  have cz : z+(c-z)=c := by omega
  have ha : A=G+(x+(a-x)) := by rw [ax]; unfold a;omega
  have hb : B=D+(z+(c-z)) := by rw [cz]; unfold c;omega
  have hg : G=t*(x+(a-x))+x := by rw [ax,mul_comm];exact (Nat.div_add_mod G a).symm
  have hd : D=u*(z+(c-z))+z := by rw [cz,mul_comm];exact (Nat.div_add_mod D c).symm
  by_cases h : t≠u ∨ x=0 ∨ z=0
  · exact balanced_at _ _ _ _ _ _ _ _ _ _ ha hg hb hd ht hA hc h
  push Not at h
  rw [← h.1] at hd
  exact balanced_positive _ _ _ _ _ _ _ _ _ ha hg hb hd ht (by omega) (by omega) (by omega) (by omega) hc

#print axioms free_table
#print axioms all_dimensions
end
end ResearchVerification.Friedland.RectH2.Chain

/- ChartStrip -/
namespace ResearchVerification.Friedland.RectH2.Chain
open LocalParameters PartialTangent DenseSupportWitness FourierPoles
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def LocalSize (b T q p : ℕ) : Prop :=
  AtSize (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat

theorem unbalanced_local {b T q p : ℕ} (h : NarrowChart b T q p) (hu : Unbalanced T p) :
    LocalSize b T q p := by
  have hG := h.positive_G
  have ha := h.positive_a0
  have ht := h.three_a0
  have hf := h.free_labels
  unfold a0 at ha ht hf
  obtain ⟨hq,_,hp,_,_⟩ := signed_identities b T q p
  have hd := hu.2.2.1
  have hb := hu.2.2.2
  unfold LocalSize
  apply all_dimensions <;> omega

/-- This is precisely where the diagonal repair and the final lift are needed.
Do not use this proposition as a theorem without proving it. -/
def LiftRemaining : Prop := ∀ b T q p : ℕ, NarrowChart b T q p → Unbalanced T p →
  ¬ localTest b T q p → LocalSize b T q p → Witness b T q p

theorem apply_local (lift : LiftRemaining) {b T q p : ℕ} (h : NarrowChart b T q p) :
    Witness b T q p := by
  by_cases ht : localTest b T q p
  · exact partial_block b T q p h ht
  rcases classify h with hd|he|hl|hu
  · exact dense_gate b T q p h hd
  · exact UnequalFloorWitness.unequal_gate b T q p h he
  · exact aligned_gate b T q p h hl
  exact lift b T q p h hu ht (unbalanced_local h hu)

theorem strip_of_lift (lift : LiftRemaining) (b c : ℕ) (hb : 5≤b) (hs : b<c)
    (hc : c<2*(b-1)) (hl : 26*b<15*expected b c) (hr : 4*expected b c<7*b) :
    BoundedWitness b c (expected b c) := by
  obtain ⟨T₁,T₂,p₁,p₂,hT,hp,_,_,_,_,_,_,h₁,h₂⟩ :=
    NarrowStrip.split b c hb hs hc hl hr
  have l := apply_local lift h₁
  have r := apply_local lift h₂
  rw [← hp] at l r
  have h := SupportedGluing.two_blocks l r
  rw [hT,hp] at h
  exact bounded_of_complex h

/-- The second local format in §6, evaluated at actual widths. -/
def secondSize (b c : ℕ) : Prop :=
  let r := expected b c
  LocalSize b (c-b-1) r (2*r-3*b)

theorem examples_second :
    secondSize 19 27 ∧ secondSize 121 167 ∧ secondSize 91 126 ∧
    secondSize 214 294 ∧ secondSize 243 335 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply all_dimensions <;> decide +kernel
#print axioms unbalanced_local
#print axioms strip_of_lift
#print axioms examples_second
end ResearchVerification.Friedland.RectH2.Chain
