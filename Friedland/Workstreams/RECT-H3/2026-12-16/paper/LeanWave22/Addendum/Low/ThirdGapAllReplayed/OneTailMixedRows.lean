import OneTailData

namespace RectangularH3.OneSided.Many.Unary
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m n : ℕ} [NeZero m]

def core (u : Fin 2) (i : Fin n) : Wide m n := .inl (.inl u,i)

def tail : Wide m n := .inr ()

def mixY (i₀ : Fin n) : Wide m n → Wide m n → ℂ
  | .inl (.inl u,i) => pAxis (core 0 i) + pAxis (core 1 i) +
      if u=1 ∧ i=i₀ then pAxis tail else 0
  | .inl (.inr d,i) => pAxis (.inl (.inr (rot i d),i))
  | .inr _ => pAxis tail + pAxis (core 0 i₀)

def mixV : Option (Wide m n) → ℂ
  | some (.inl (.inr _,_)) => 1
  | _ => 0

def mixParam (i₀ : Fin n) : SharedVar (Wide m n) → ℂ :=
  Sum.elim (fun jp => mixY i₀ jp.1 jp.2) mixV

theorem mix_old (d : Fin m) (i₀ : Fin n) (t : Fin m) (i : Fin n) :
    sharedRel (mask wideGroup d (mixParam i₀)) (some (.inl (.inr t,i))) =
    if rot i t=d then pAxis (.inl (.inr d,i)) else 0 := by
  rw [mask_some]
  change (if rot i t=d then pAxis (Sum.inl (.inr (rot i t),i) : Wide m n) else 0) = _
  split <;> simp_all

theorem mix_transfer (i₀ i : Fin n) (u : Fin 2) (d : Fin m)
    (s : Option (Wide m n) → ℂ) (f : Wide m n → ℂ) :
    markThird (mask wideGroup d (mixParam i₀)) s (some (core u i)) f =
      ∑ j : Fin n, f (.inl (.inr d,j)) /
        (-s (some (core u i)) + s (some (.inl (.inr ((rot j).symm d),j)))) := by
  let src (j : Fin n) : Option (Wide m n) :=
    some (.inl (.inr ((rot j).symm d),j))
  have hsrc : Function.Injective src := fun _ _ e =>
    (Prod.mk.inj (Sum.inl.inj (Option.some.inj e))).2
  have hv (j : Option (Wide m n)) : sharedV (mask wideGroup d (mixParam i₀)) j=mixV j := rfl
  unfold markThird
  simp only [hv,show mixV (some (core u i))=0 from rfl,sub_zero]
  symm
  refine Fintype.sum_of_injective src hsrc _ _ ?_ ?_
  · intro t ht
    rcases t with _ | t
    · simp [mixV]
    rcases t with ⟨g',j⟩ | _
    · rcases g' with x | v
      · simp [mixV]
      · by_cases he : rot j v=d
        · have he' : (rot j).symm d=v := by rw [←he,Equiv.symm_apply_apply]
          exact (ht ⟨j,by simp [src,he']⟩).elim
        · rw [mix_old,if_neg he]
          simp [sharedDot]
    · simp [mixV]
  · intro j
    dsimp only [src]
    rw [mix_old,Equiv.apply_symm_apply,if_pos rfl]
    simp [mixV,sharedDot,pAxis,sub_eq_add_neg,add_comm,div_eq_mul_inv,mul_comm]

theorem mix_pair (i₀ i : Fin n) (u : Fin 2) (f : Wide m n → ℂ) :
    markFirst (mask wideGroup (wideGroup (core u i)) (mixParam i₀)) (some (core u i)) f =
    f (core 0 i)+f (core 1 i)+ if u=1 ∧ i=i₀ then f tail else 0 := by
  unfold markFirst
  rw [mask_some,if_pos rfl]
  change sharedDot (pAxis (core 0 i) + pAxis (core 1 i) +
      if u=1 ∧ i=i₀ then pAxis tail else 0) f = _
  by_cases h : u=1 ∧ i=i₀ <;>
    simp [h,sharedDot,pAxis,ite_mul,add_mul,Finset.sum_add_distrib]

theorem mix_tail (i₀ : Fin n) (f : Wide m n → ℂ) :
    markFirst (mask wideGroup 0 (mixParam i₀)) (some tail) f =
    f tail+f (core 0 i₀) := by
  unfold markFirst
  rw [mask_some,if_pos (show wideGroup (tail (m:=m) (n:=n))=0 from rfl)]
  change sharedDot (pAxis tail+pAxis (core 0 i₀)) f=_
  simp [sharedDot,pAxis,ite_mul,add_mul,Finset.sum_add_distrib]

theorem weighted_first (v : SharedVar (Wide m n) → ℂ)
    (lam f : Wide m n → ℂ) (j : Option (Wide m n)) :
    markSecond v lam j f=markFirst v j (fun p => lam p*f p) := by
  unfold markFirst markSecond sharedDot
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms mix_transfer
#print axioms mix_pair
#print axioms mix_tail
end
end RectangularH3.OneSided.Many.Unary
