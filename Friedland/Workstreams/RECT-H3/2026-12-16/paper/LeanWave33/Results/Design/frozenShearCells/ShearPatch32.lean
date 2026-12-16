import ShearDebt32
import ModTwoHead29

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
open ModTwo
variable {n d f : ℕ}

def part (n : ℕ) (i : Fin 5) := ModTwo.node n i
def fixed (n : ℕ) := part n 0

theorem partial_head (a : Fin (ModTwo.t n)) :
    ∃ k, 3*k+2=(ModTwo.t n-1)*ModTwo.t n ∧
      Pack k (fun S : Lab (ModTwo.t n) d f => Owned a S →
        ∀ i j, ¬Unpaid i j → ∀ w, cell (.inl i) (y (.inl j)) w ∈ S) := by
  let α : Fin (ModTwo.t n) → Row (ModTwo.t n) d := Sum.inl
  let β : Fin (ModTwo.t n) → Col (ModTwo.t n) d f := fun j => y (.inl j)
  obtain ⟨K,F,X,Y,hk,head⟩ := old_head (by omega : 0<n+1) (α ∘ old n) (β ∘ old n)
  let : Fintype K := F
  let A : K ⊕ Added n → Row (ModTwo.t n) d → ℂ := Sum.elim X (addedX α)
  let B : K ⊕ Added n → Col (ModTwo.t n) d f → ℂ := Sum.elim Y (addedY β)
  refine ⟨Fintype.card (K ⊕ Added n),?_,Pack.ofType rfl A B ?_⟩
  · simp only [Added,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,ModTwo.t]
    rw [Nat.mul_add,hk]
    rw [show 3*(n+1)-1=3*n+2 by omega, show 3*(n+1)+2-1=3*n+4 by omega]
    ring
  · intro S prod H
    have past := head S (fun i j => H.oldRow (old n i) j) (fun i j => H.oldCol i (old n j))
      (fun i => H.diag (.inl (old n i))) (fun k => prod (.inl k))
    exact head_except_two S α β H.oldRow H.oldCol (fun i => H.diag (.inl i)) past
      (fun k => prod (.inr k))

def target (n : ℕ) : Fin 3 ↪ Fin (ModTwo.t n) where
  toFun i := part n (if i=0 then 4 else i.castAdd 2)
  inj' i j e := by
    have eq := (node n).injective e
    have hval := congrArg Fin.val eq
    split_ifs at hval <;> (try simp only [Fin.val_castAdd] at hval) <;> omega

theorem target_ne (n) (i) : fixed n≠target n i := by
  intro e
  have eq := (node n).injective e
  have hval := congrArg Fin.val eq
  split_ifs at hval <;> (try simp only [Fin.val_castAdd] at hval) <;> omega

def due (n : ℕ) : Option (Fin d) → Bool ↪ Owner (ModTwo.t n) d
  | none => ⟨fun b => .inl (part n (if b then 2 else 1)),by
      rintro (_|_) (_|_) <;> simp [part,(node n).injective.eq_iff]⟩
  | some p => ⟨fun b => .inr (p,b),fun _ _ e => congrArg Prod.snd (Sum.inr.inj e)⟩

theorem pay_all {r : Option (Fin d) → Fin (ModTwo.t n)}
    (r0 : r none=part n 4) (a : Fin (ModTwo.t n)) {u : ℕ}
    (E : (Fin u × Fin 3) ≃ Option (Fin d)) (hr : ∀ k, Function.Injective (fun i => r (E (k,i)))) :
    Pack (u*2) (fun S : Lab (ModTwo.t n) d f => Owned a S →
      (∀ i j, r i≠r j → DebtPaid S (r i) (due n j)) → ∀ i, DebtPaid S (r i) (due n i)) := by
  have ne (i : Option (Fin d)) (b) : Sum.inl (r i)≠due n i b := by
    cases i with
    | some p => intro e;cases e
    | none =>
      rw [r0]
      cases b <;> simp [due,part,(node n).injective.eq_iff]
  let z (k : Fin u) : Fin 3 ↪ Fin (ModTwo.t n) := ⟨fun i => r (E (k,i)),hr k⟩
  let v (k : Fin u) (i : Fin 3) := due n (E (k,i))
  have P := Pack.each (R:=fun k : Fin u => fun S : Lab (ModTwo.t n) d f => Owned a S →
    (∀ i j, i≠j → DebtPaid S (z k i) (v k j)) → ∀ i, DebtPaid S (z k i) (v k i))
    (fun k => settle a (z k) (v k) (fun i b => ne (E (k,i)) b))
  rw [Fintype.card_fin] at P
  apply P.map
  intro S p H h i
  obtain ⟨⟨k,l⟩,rfl⟩ := E.surjective i
  exact p k H (fun i j hij => h _ _ ((hr k).ne hij)) l

#print axioms partial_head
#print axioms target_ne
#print axioms pay_all
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
