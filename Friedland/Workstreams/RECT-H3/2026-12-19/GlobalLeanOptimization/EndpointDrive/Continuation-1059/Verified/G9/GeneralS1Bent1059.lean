import GeneralS1Expanded1015
namespace RectangularH3.GeneralS1
open RectangularH3.Nodal RectangularH3.Gale
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Add a high-degree difference row X^(q+1)-t_j X^q, not a unit
row. All old marks retain their pair coordinates exactly. -/
def bentX {q : ℕ} (t : J→ℂ) (x : J×Fin q→Fin (q+1)→ℂ) (p : J×Fin (q+1)) : Fin (q+2)→ℂ :=
 Fin.lastCases (Fin.lastCases 1 (Fin.lastCases (-t p.1) (fun _ : Fin q=>0)))
   (fun l : Fin q=>Fin.lastCases 0 (x (p.1,l))) p.2

omit [Fintype J] [DecidableEq J] in
theorem bent_dot_old1059 {q : ℕ} (t : J→ℂ) (x : J×Fin q→Fin (q+1)→ℂ)
 (F : J⊕Unit→Fin (q+2)→ℂ) (p : J×Fin q) (k : J⊕Unit) :
 (∑ i : Fin (q+2),bentX t x (p.1,p.2.castSucc) i*F k i)=
 ∑ i : Fin (q+1),x p i*F k i.castSucc := by
 rw [Fin.sum_univ_castSucc]
 simp only [bentX,Fin.lastCases_castSucc,Fin.lastCases_last,zero_mul,add_zero]

theorem bent_restrict_ann1059 {q : ℕ} (t : J→ℂ) (x : J×Fin q→Fin (q+1)→ℂ)
 {p : J×Fin q} {F : J⊕Unit→Fin (q+2)→ℂ}
 (H : Ann (bentX t x) ownerY (p.1,p.2.castSucc) F) :
 Ann x ownerY p (fun k i=>F k i.castSucc) := by
 constructor
 · intro p'
   have h:=H.1 (p'.1,p'.2.castSucc)
   simp_rw [bent_dot_old1059 t x F p'] at h
   simpa [ownerY] using h
 · constructor
   · intro i
     simpa [ownerY] using H.2.1 i.castSucc
   · intro k
     exact (bent_dot_old1059 t x F p k) ▸ H.2.2 k

/-- Single new-radial row is precisely a two-coordinate recurrence. -/
theorem bent_radial1059 {q : ℕ} (t : J→ℂ) (x : J×Fin q→Fin (q+1)→ℂ)
 {p : J×Fin q} {F : J⊕Unit→Fin (q+2)→ℂ}
 (H : Ann (bentX t x) ownerY (p.1,p.2.castSucc) F) (k : J) :
 F (.inl k) (Fin.last (q+1))-t k*F (.inl k) (Fin.last q).castSucc+
 (q:ℂ)*(F (.inr ()) (Fin.last (q+1))-t k*F (.inr ()) (Fin.last q).castSucc)=0 := by
 have h := H.1 (k,Fin.last q)
 have hQ (u : J⊕Unit) :
    (∑ i : Fin (q+2),bentX t x (k,Fin.last q) i*F u i)=
      F u (Fin.last (q+1))-t k*F u (Fin.last q).castSucc := by
   rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
   simp only [bentX,Fin.lastCases_last,Fin.lastCases_castSucc,zero_mul,Finset.sum_const_zero,one_mul,zero_add,neg_mul]
   ring
 simp_rw [hQ] at h
 simpa [ownerY,Fintype.sum_sum_type,ite_mul] using h

theorem bent_selected1059 {q : ℕ} (t : J→ℂ) (x : J×Fin q→Fin (q+1)→ℂ)
 {p : J×Fin q} {F : J⊕Unit→Fin (q+2)→ℂ}
 (H : Ann (bentX t x) ownerY (p.1,p.2.castSucc) F) (i : Fin (q+2)) :
 F (.inl p.1) i+(p.2.val:ℂ)*F (.inr ()) i=0 := by
 simpa [ownerY,Fintype.sum_sum_type,ite_mul] using H.2.1 i

theorem bent_star_recurrence1059 {q : ℕ} (t : J→ℂ) (x : J×Fin q→Fin (q+1)→ℂ)
 {p : J×Fin q} {F : J⊕Unit→Fin (q+2)→ℂ}
 (H : Ann (bentX t x) ownerY (p.1,p.2.castSucc) F) :
 F (.inr ()) (Fin.last (q+1))=t p.1*F (.inr ()) (Fin.last q).castSucc := by
 have h0:=bent_selected1059 t x H (Fin.last (q+1))
 have h1:=bent_selected1059 t x H (Fin.last q).castSucc
 have hr:=bent_radial1059 t x H p.1
 have h : ((q:ℂ)-(p.2.val:ℂ))*
   (F (.inr ()) (Fin.last (q+1))-t p.1*F (.inr ()) (Fin.last q).castSucc)=0 := by
   linear_combination hr-h0+t p.1*h1
 have hn : (q:ℂ)≠(p.2.val:ℂ) := by
   intro h'
   have he:q=p.2.val:=by exact_mod_cast h'
   have :=p.2.isLt
   omega
 exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn))

/-- The recurrence extends either a zero old column or a full moment
line, using exactly the same selected mark and new radial. -/
theorem bent_column_zero1059 {q : ℕ} (t : J→ℂ) (x : J×Fin q→Fin (q+1)→ℂ)
 {p : J×Fin q} {F : J⊕Unit→Fin (q+2)→ℂ}
 (H : Ann (bentX t x) ownerY (p.1,p.2.castSucc) F)
 (hStar : ∀ i : Fin (q+1),F (.inr ()) i.castSucc=0)
 (k : J) (hk : ∀ i : Fin (q+1),F (.inl k) i.castSucc=0) :
 F (.inl k)=0 := by
 have hs := bent_star_recurrence1059 t x H
 rw [hStar] at hs
 simp at hs
 have hr:=bent_radial1059 t x H k
 rw [hk,hStar,hs] at hr
 simp at hr
 funext i
 refine Fin.lastCases ?_ (fun j=>?_) i
 · exact hr
 · exact hk j

#print axioms bent_dot_old1059
#print axioms bent_restrict_ann1059
#print axioms bent_radial1059
#print axioms bent_selected1059
#print axioms bent_star_recurrence1059
#print axioms bent_column_zero1059
end RectangularH3.GeneralS1
