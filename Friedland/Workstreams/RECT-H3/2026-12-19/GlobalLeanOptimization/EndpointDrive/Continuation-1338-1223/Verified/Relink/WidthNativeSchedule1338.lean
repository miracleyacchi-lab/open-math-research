import WidthSingleLowSchedule1338
namespace RectangularH3.WidthStep

/-- Reindex the actual grouped graph on the original Fin a, Fin r
labels. Every secured edge has exactly one matched high endpoint;
it has no paired low endpoint. These facts, exact degrees and no
paired high/low edge are the requirements of the simultaneous ω
and first-order correction proof. -/
theorem width_native_schedule1338 {a r l k : ℕ} (ha:4≤a) (hl:1≤l)
    (hla : 2*l<a) (hk:2≤k) (hR:2*r=a*k+(a-l))
    (hCap1 : 2≤l→2*k-1≤r-l ∧ k+1≤r-l)
    (hCap2 : l=1→5≤a ∧ 2*k≤r-1 ∧ k+1≤r-1) :
    ∃ f g : Fin r→Fin a, ∃ H L : Fin l↪Fin a, ∃ sec : Fin l↪Fin r,
      let inc := fun i e=>i=f e∨i=g e
      (∀ x y,H x≠L y) ∧
      (∀ e,f e≠g e) ∧
      (∀ i,Fintype.card {e // inc i e} = if ∃ j, i=L j then k else k+1) ∧
      (∀ j e,¬(inc (H j) e ∧ inc (L j) e)) ∧
      (∀ j,inc (H j) (sec j) ∧ ¬inc (L j) (sec j)) ∧
      (∀ j j',j≠j'→¬inc (H j') (sec j)) := by
  classical
  let u:=a-2*l
  let m:=r-l
  have hu : 2*l+u=a := by dsimp[u];omega
  have hlr : l≤r := by
    have h := Nat.mul_le_mul_left a hk
    rw [Nat.mul_comm a 2] at h
    omega
  have hm : l+m=r := by dsimp[m];omega
  -- The two physical schedules share precisely this common interface.
  have hSchedule :
      ∃ f g : Fin l⊕Fin m→WidthVertices1338 l u,
        (∀ j, f (.inl j)=.inl j ∧
          ∀ j',g (.inl j)≠(.inl j' : WidthVertices1338 l u)) ∧
        (∀ e,pairGroup1338 (f e)≠pairGroup1338 (g e)) ∧
        (∀ i,Fintype.card {e // i=f e∨i=g e}=widthDegree1338 k i) := by
    by_cases hL : 2≤l
    · have hS : l*(2*k-1)+u*(k+1)=2*m := by
        have hMul : a*k=(2*l)*k+u*k := by rw [←Nat.add_mul,hu]
        have hT : l*(2*k-1)+l=2*l*k := by
          rw [←Nat.mul_add_one,show 2*k-1+1=2*k by omega]
          ring
        rw [Nat.mul_add,Nat.mul_one]
        have h2r : 2*r=2*l*k+u*k+l+u := by omega
        omega
      obtain ⟨f,g,hSec,hG,hD⟩ := width_cycle_schedule1338 hL hk hS
        (hCap1 hL).1 (hCap1 hL).2
      refine ⟨f,g,fun j=>⟨(hSec j).1,?_⟩,hG,hD⟩
      intro j'
      rw [(hSec j).2]
      exact Sum.inr_ne_inl
    · have h1 : l=1 := by omega
      subst l
      have hU : 0<u := by omega
      let p:=u-1
      have hp : p+1=u := by dsimp[p];omega
      have hS : 3*k+p*(k+1)=2*m := by
        have hMu : a*k=2*k+u*k := by rw [←Nat.add_mul,hu]
        have huK : u*k=p*k+k := by
          calc
            _ = (p+1)*k := by rw [hp]
            _ = _ := by rw [Nat.add_mul,Nat.one_mul]
        rw [Nat.mul_add,Nat.mul_one]
        have h := hR
        omega
      have hC := hCap2 rfl
      have hEq : m=r-1 := rfl
      obtain ⟨f,g,hSec,hG,hD⟩ := width_single_low_schedule1338 (u:=p) hk hS
        (by omega) (by omega)
      -- replace only the definitional count of unused high vertices.
      rw [←hp]
      refine ⟨f,g,fun j=>⟨(hSec j).1,?_⟩,hG,hD⟩
      intro j'
      rw [(hSec j).2]
      exact Sum.inr_ne_inl
  obtain ⟨f0,g0,hSec,hGroup,hDegree⟩ := hSchedule
  let A0:=WidthVertices1338 l u
  let E0:=Fin l⊕Fin m
  let pA : A0≃Fin a := Fintype.equivFinOfCardEq (by simp [A0];omega)
  let pE : E0≃Fin r := Fintype.equivFinOfCardEq (by simp[E0];omega)
  let f : Fin r→Fin a := fun e=>pA (f0 (pE.symm e))
  let g : Fin r→Fin a := fun e=>pA (g0 (pE.symm e))
  let H : Fin l↪Fin a := ⟨fun j=>pA (.inl j),fun x y h=>Sum.inl.inj (pA.injective h)⟩
  let L : Fin l↪Fin a := ⟨fun j=>pA (.inr (.inl j)),fun x y h=>Sum.inl.inj (Sum.inr.inj (pA.injective h))⟩
  let sec : Fin l↪Fin r := ⟨fun j=>pE (.inl j),fun x y h=>Sum.inl.inj (pE.injective h)⟩
  have hFG (e : E0) : f0 e≠g0 e := fun h=>hGroup e (congrArg pairGroup1338 h)
  have hInc (i : A0) (e : E0) :
      (pA i=f (pE e)∨pA i=g (pE e)) ↔ (i=f0 e∨i=g0 e) := by
    simp [f,g,pA.injective.eq_iff]
  refine ⟨f,g,H,L,sec,?_,?_,?_,?_,?_,?_⟩
  · intro x y h
    exact Sum.inl_ne_inr (pA.injective h)
  · intro e h
    exact hFG (pE.symm e) (pA.injective h)
  · intro i
    let i0:=pA.symm i
    have hi : i=pA i0 := (pA.apply_symm_apply i).symm
    rw [hi]
    let P : {e : Fin r // pA i0=f e∨pA i0=g e} ≃
        {e : E0 // i0=f0 e∨i0=g0 e} := {
      toFun e := ⟨pE.symm e.val,by
        apply (hInc i0 (pE.symm e.val)).mp
        simpa using e.property⟩,
      invFun e := ⟨pE e.val,(hInc i0 e.val).mpr e.property⟩,
      left_inv e:=by apply Subtype.ext; exact pE.apply_symm_apply _,
      right_inv e:=by apply Subtype.ext; exact pE.symm_apply_apply _ }
    rw [Fintype.card_congr P,hDegree i0]
    rcases i0 with j|j|j
    · have hn : ¬∃ x, pA (.inl j)=L x := by
        rintro ⟨x,h⟩
        exact Sum.inl_ne_inr (pA.injective h)
      change k+1=(if ∃ x,pA (.inl j)=L x then k else k+1)
      rw [if_neg hn]
    · have hp : ∃ x, pA (.inr (.inl j))=L x := ⟨j,rfl⟩
      change k=(if ∃ x,pA (.inr (.inl j))=L x then k else k+1)
      rw [if_pos hp]
    · have hn : ¬∃ x, pA (.inr (.inr j))=L x := by
        rintro ⟨x,h⟩
        exact Sum.inr_ne_inl (Sum.inr.inj (pA.injective h))
      change k+1=(if ∃ x,pA (.inr (.inr j))=L x then k else k+1)
      rw [if_neg hn]
  · intro j e h
    let e0:=pE.symm e
    have he : e=pE e0 := (pE.apply_symm_apply e).symm
    rw [he] at h
    have hH : (.inl j : A0)=f0 e0∨(.inl j : A0)=g0 e0 := (hInc _ _).mp h.1
    have hL : (.inr (.inl j) : A0)=f0 e0∨(.inr (.inl j) : A0)=g0 e0 := (hInc _ _).mp h.2
    rcases hH with hH|hH <;> rcases hL with hL|hL
    · exact Sum.inl_ne_inr (hH.trans hL.symm)
    · apply hGroup e0
      rw [←hH,←hL]
      rfl
    · apply hGroup e0
      rw [←hL,←hH]
      rfl
    · exact Sum.inl_ne_inr (hH.trans hL.symm)
  · intro j
    have hH : (.inl j : A0)=f0 (.inl j) := (hSec j).1.symm
    refine ⟨(hInc _ _).mpr (Or.inl hH),?_⟩
    intro h
    have hL := (hInc (.inr (.inl j)) (.inl j)).mp h
    rcases hL with hL|hL
    · exact Sum.inr_ne_inl (hL.trans hH.symm)
    · apply hGroup (.inl j)
      rw [←hH,←hL]
      rfl
  · intro j j' hne h
    have hH := (hInc (.inl j') (.inl j)).mp h
    rcases hH with hH|hH
    · exact hne (Sum.inl.inj (hH.trans (hSec j).1)).symm
    · exact (hSec j).2 j' hH.symm

#print axioms width_native_schedule1338
end RectangularH3.WidthStep
