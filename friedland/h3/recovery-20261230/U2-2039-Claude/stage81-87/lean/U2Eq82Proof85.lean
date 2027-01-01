import U2Group84
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
namespace Pack77

theorem Achieved.lower {n n':ℕ} (h:Achieved P d Q e x m n) (le:n'≤n):
    Achieved P d Q e x m n':=by
  obtain ⟨a,b,s,t,r⟩:=h
  exact ⟨a,b,s,t,le.trans r⟩

theorem value85 (x:ℕ) (hp:l≤P) (pay:P*d≤(P-3)*l):
    min (x*l) (P*d)≤Abound x l P d:=by
  unfold Abound
  split
  · rename_i h
    rcases h with rfl|rfl <;> simp
  split
  · rename_i h
    rw [min_eq_left hp]
    by_cases hx:x≤d
    · rw [min_eq_left hx]
      exact min_le_left _ _
    rw [min_eq_right (le_of_not_ge hx)]
    have he:P=l:=le_antisymm (h.resolve_right hx) hp
    rw [he,Nat.mul_comm d l]
    exact min_le_right _ _
  apply le_min (min_le_right _ _)
  rw [Nat.mul_comm l]
  have m:min (x*l) (P*d)≤min x (P-3)*l:=by
    rcases le_total x (P-3) with a|a
    · rw [min_eq_left a]
      exact min_le_left _ _
    rw [min_eq_right a]
    exact (min_le_right _ _).trans pay
  exact m.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem add85 {n n' a b c f:ℕ} (lo:v*l≤n) (hi:n≤(v+1)*l)
    (ha:min ((v+1)*l) n ≤ a) (hb:min ((w+1)*l) n'≤b)
    (hc:min (v*l) n≤c) (hf:min (w*l) n'≤f):
    min ((v+w+1)*l) (n+n')≤min (a+b) (c+f+l):=by
  rw [min_eq_right hi] at ha
  rw [min_eq_left lo] at hc
  simp only [Nat.add_mul,Nat.one_mul] at hi hb ⊢
  omega

/-- 第24版の式 (82)。共有する座標が必要な場合も含む。 -/
theorem eq82_85 (hp:d+1≤P) (hq:e+1≤Q)
    (pl:l≤P) (ql:l≤Q) (pa:P*(d+1)≤(P-3)*l) (qa:Q*(e+1)≤(Q-3)*l) (x:ℕ):
    Achieved P d Q e x l (min (x*l) (P*(d+1)+Q*(e+1))):=by
  by_cases less:x*l≤P*(d+1)
  · have low:=value85 x pl pa
    rw [min_eq_left less] at low
    exact (split hp hq x 0 l).lower ((min_le_left _ _).trans (low.trans (Nat.le_add_right _ _)))
  let v:=P*(d+1)/l
  have hl:0<l:=by
    by_contra! h
    have he:l=0:=by omega
    simp [he] at less
  have vx:v<x:=(Nat.div_lt_iff_lt_mul hl).mpr (by omega)
  let w:=x-1-v
  have hx:x=v+w+1:=by unfold w;omega
  rw [hx]
  have lo:v*l≤P*(d+1):=Nat.div_mul_le_self _ _
  have hi:P*(d+1)≤(v+1)*l:=by
    have h:=Nat.mod_add_div (P*(d+1)) l
    have h':=Nat.mod_lt (P*(d+1)) hl
    rw [Nat.mul_comm l] at h
    unfold v
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact (merged hp hq v w l).lower (add85 lo hi (value85 _ pl pa)
    (value85 _ ql qa) (value85 _ pl pa) (value85 _ ql qa))

theorem Uniform.eq82 {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ} (h:Uniform a b)
    (hp:d+1≤P) (hq:e+1≤Q) (hx:x≤K) (hm:m≤l)
    (pl:m≤P) (ql:m≤Q) (pa:P*(d+1)≤(P-3)*m) (qa:Q*(e+1)≤(Q-3)*m)
    (c:Fin P→ℂ) (c':Fin Q→ℂ):
    min (x*m) (P*(d+1)+Q*(e+1)) ≤
    finrank ℂ (span ℂ ((a.cut hx hm).group c ∪ (b.cut hx hm).group c')):=by
  rw [←dimension_eq]
  exact h.2.2 hx hm (eq82_85 hp hq pl ql pa qa x)

#print axioms eq82_85
#print axioms Uniform.eq82
end Pack77
end
end RectangularH3.U2Jan
