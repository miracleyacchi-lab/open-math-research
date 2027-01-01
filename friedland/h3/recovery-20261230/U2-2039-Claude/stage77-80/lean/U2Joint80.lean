import U2Simul79
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}

namespace Pack77

theorem dimension_eq (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ)
    (c:Fin P→ℂ) (c':Fin Q→ℂ) :
    dimension a b = finrank ℂ (span ℂ (a.group c ∪ b.group c')):=by
  unfold dimension
  rw [← pair_span a b 0 0,pair_span a b c c']

theorem from_spaces {n:ℕ} {s v c:Fin P→ℂ} {s' v' c':Fin Q→ℂ}
    {Y:Fin P→Fin x→ℂ} {Y':Fin Q→Fin x→ℂ} {z:Fin P→Fin m→ℂ} {z':Fin Q→Fin m→ℂ}
    {W:Submodule ℂ (Fin P→ℂ)} {W':Submodule ℂ (Fin Q→ℂ)}
    (hs:Function.Injective s) (hw:finrank ℂ W=d) (hs':Function.Injective s') (hw':finrank ℂ W'=e)
    (hr:n≤finrank ℂ (span ℂ (family69 (le_refl P) s v c Y z W ∪
        family69 (le_refl Q) s' v' c' Y' z' W'))) :
    Achieved P d Q e x m n:=by
  obtain ⟨t,ht⟩:=basis_W W hw
  obtain ⟨t',ht'⟩:=basis_W W' hw'
  refine ⟨⟨s,v,Y,z,t⟩,⟨s',v',Y',z',t'⟩,hs,hs',?_⟩
  rw [dimension_eq _ _ c c']
  rw [←ht,←ht'] at hr
  exact hr

theorem split (hp:d+1≤P) (hq:e+1≤Q) (v w m:ℕ):
    Achieved P d Q e (v+w) m (Abound v m P (d+1)+Abound w m Q (e+1)):=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hs,hw,hs',hw',hr⟩:=jsplit_realized (v:=v) (w:=w) (l:=m) hp hq
  exact from_spaces hs hw hs' hw' hr

theorem Uniform.split_all {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ}
    (h:Uniform a b) (hp:d+1≤P) (hq:e+1≤Q) {v w:ℕ}
    (hx:v+w≤K) (hm:m≤l) (c:Fin P→ℂ) (c':Fin Q→ℂ) :
    Abound v m P (d+1)+Abound w m Q (e+1) ≤
      finrank ℂ (span ℂ ((a.cut hx hm).group c ∪ (b.cut hx hm).group c')):=by
  rw [←dimension_eq]
  exact h.2.2 hx hm (split hp hq v w m)

theorem joint_all (hp:d+1≤P) (hq:e+1≤Q) (K l:ℕ) :
    ∃ (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ),
      a.Proper ∧ b.Proper ∧
      ∀ (v w m:ℕ) (hx:v+w≤K) (hm:m≤l) (c:Fin P→ℂ) (c':Fin Q→ℂ),
      Abound v m P (d+1)+Abound w m Q (e+1) ≤
      finrank ℂ (span ℂ ((a.cut hx hm).group c ∪ (b.cut hx hm).group c')):=by
  obtain ⟨a,b,h⟩:=simultaneous (by omega:d≤P) (by omega:e≤Q) K l
  exact ⟨a,b,h.1,h.2.1,fun _ _ _ hx hm=>h.split_all hp hq hx hm⟩

#print axioms split
#print axioms joint_all
end Pack77
end
end RectangularH3.U2Jan
