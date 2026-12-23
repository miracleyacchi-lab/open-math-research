import FourPairedCarry1550
import FourIntervalCoefficients1338
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section
theorem paired_full_carry1550 {l q v a : ℕ} (hl:0<l) (hq:0<q)
    (hv:0<v) (hvl:v<l) (π : Equiv.Perm (Fin l))
    (hπ : ∀j,(π j).val=(j.val+v)%l) (β:Fin l→ℂ) (hβ:∀j,β j≠0)
    (M:Matrix (Fin l) (Fin l) ℂ[X])
    (hM:∀i j,natDegree (M i j)≤carryDegrees1338 l q v j)
    (hLead:∀i j,(M i j).coeff (carryDegrees1338 l q v j)=if i=π j then β j else 0)
    (h0:∀i j,(M i j).coeff 0=if i=j then 1 else 0)
    (X₀:ℕ→Fin l→ℂ) (g:Fin l→ℂ[X]) :
    let b := a+q*l+v
    let N := intervalWidth1338 l a b
    let s := intervalCarry1338 l a
    let s' := intervalCarry1338 l b
    let f := intervalPoly1338 X₀ (a/l) N
    M*ᵥg=f →
    (s≠0→∀i:Fin l,i.val<l-s→(f i).coeff 0=0) →
    (∀i:Fin l,i.val<l-s'→(f i).coeff (N-1)=0) ∧
    ((∀i:Fin l,(f i).coeff (N-1)=0)→f=0) := by
  dsimp only
  intro hg hfirst
  let b := a+q*l+v
  let N := intervalWidth1338 l a b
  let s := intervalCarry1338 l a
  let s' := intervalCarry1338 l b
  let f := intervalPoly1338 X₀ (a/l) N
  let F := M*ᵥg
  change F=f at hg
  change s≠0→∀i:Fin l,i.val<l-s→(f i).coeff 0=0 at hfirst
  change (∀i:Fin l,i.val<l-s'→(f i).coeff (N-1)=0) ∧
    ((∀i:Fin l,(f i).coeff (N-1)=0)→f=0)
  have hsplit : (s=0 ∧ N=q+1 ∧ s'=l-v) ∨
    (v≤s ∧ 0<s ∧ N=q+1 ∧ s'=s-v) ∨
    (0<s ∧ s<v ∧ N=q+2 ∧ s'=l-v+s) :=
    interval_full_split_arithmetic1338 hl hq hv hvl (a:=a)
  have hfd : ∀i, f i=0 ∨ natDegree (f i)<N :=
    interval_poly_degree1338 X₀ (a/l) N
  have hsle : s≤l := by
    unfold s intervalCarry1338
    split_ifs <;> omega
  have hfr : s≠0→∀i:Fin l,i.val<l-s→(F i).coeff 0=0 := by
    rw [hg];exact hfirst
  rcases hsplit with ⟨hs,hN,hs'⟩|⟨hslo,hs,hN,hs'⟩|⟨hs,hsv,hN,hs'⟩
  · have hdf : ∀i, F i=0 ∨ natDegree (F i)<q+1 := by
      rw [hg];rw [←hN];exact hfd
    have hc := paired_q1_carry1550 (l:=l) (q:=q) (v:=v) (s:=s) hq hvl hsle π hπ β hβ M hM hLead h0 g hdf hfr
    change (∀i:Fin l,i.val<(if s=0 then v else l+v-s)→(F i).coeff q=0) ∧
      ((∀i:Fin l,(F i).coeff q=0)→F=0) at hc
    rw [hs,if_pos rfl,hg] at hc
    have hsx : l-s'=v := by omega
    rw [hN,show q+1-1=q by omega,hsx]
    exact hc
  · have hdf : ∀i,F i=0 ∨ natDegree (F i)<q+1 := by
      rw [hg];rw [←hN];exact hfd
    have hc := paired_q1_carry1550 (l:=l) (q:=q) (v:=v) (s:=s) hq hvl hsle π hπ β hβ M hM hLead h0 g hdf hfr
    change (∀i:Fin l,i.val<(if s=0 then v else l+v-s)→(F i).coeff q=0) ∧
      ((∀i:Fin l,(F i).coeff q=0)→F=0) at hc
    rw [if_neg (by omega : s≠0),hg] at hc
    have hsx : l-s'=l+v-s := by omega
    rw [hN,show q+1-1=q by omega,hsx]
    exact hc
  · have hdf : ∀i,F i=0 ∨ natDegree (F i)<q+2 := by
      rw [hg];rw [←hN];exact hfd
    have hc := paired_q2_carry1550 (l:=l) (q:=q) (v:=v) (s:=s) hq hvl hs hsv π hπ β hβ M hM hLead h0 g hdf (hfr (by omega))
    change (∀i:Fin l,i.val<v-s→(F i).coeff (q+1)=0) ∧
      ((∀i:Fin l,(F i).coeff (q+1)=0)→F=0) at hc
    rw [hg] at hc
    have hsx : l-s'=v-s := by omega
    rw [hN,show q+2-1=q+1 by omega,hsx]
    exact hc


#print axioms paired_full_carry1550
end
end RectangularH3.Four.V24
