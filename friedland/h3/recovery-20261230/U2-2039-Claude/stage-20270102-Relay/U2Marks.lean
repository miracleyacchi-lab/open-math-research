import U2Counts73
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Finset
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 33000
set_option Elab.async false
variable {a n : ℕ} (u : Relay.Plan a) (i g : Fin a) (s : Bool)

def origin : u.Point ⊕ u.Point → Fin a := Sum.elim u.blk u.blk
structure Marks (n : ℕ) where
  mark : Fin n → u.Point
  dest : Fin n ↪ u.Point ⊕ u.Point
  group : ∀j,u.blk (mark j)=i
  star : ∀j,u.tag (mark j)=2
  loc : ∀j,u.origin (dest j)=i
  mode : ∀j,dest j=.inl (mark j) ∨ ∃k,u.toG k=g ∧ u.pt k=mark j ∧ dest j=.inr (u.p k)

theorem blank : Nonempty (u.Marks i g 0) :=
  ⟨⟨Fin.elim0,⟨Fin.elim0,fun j => Fin.elim0 j⟩,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j⟩⟩

def cap (t : Bool) := if t then u.v i else u.h i-u.v i
def offset (t : Bool) := if t then 0 else u.v i

theorem marks (lim : u.v i < u.h i)
    (size : n=0 ∨ (0<(u.bin i 2).card ∧ n≤u.cap i s+1)) :
    Nonempty (u.Marks i (send i (tone s)) n) := by
  rcases size with zero|⟨pos,len⟩
  · subst n;exact u.blank _ _
  obtain ⟨⟨b,x⟩,hx⟩ := card_pos.mp pos
  obtain ⟨eb,star⟩ := (u.mem_bin _ _ _).mp hx
  change b=i at eb
  subst b
  let y : u.Point := ⟨i,x⟩
  let idx (j : Fin n) (e : j.val≠0) : Fin (u.h i) :=
    ⟨u.offset i s+j.val-1,by unfold offset;unfold cap at len;cases s <;> simp at * <;> omega⟩
  let d : Fin n → u.Point ⊕ u.Point := fun j =>
    if e : j.val=0 then Sum.inl y else Sum.inr (u.L i (idx j e))
  have inj : Function.Injective d := by
    intro j k he
    unfold d at he
    split_ifs at he <;> try contradiction
    · exact Fin.ext (by omega)
    have eq := Sum.inr.inj he
    simp only [L,Sigma.mk.injEq,heq_eq_eq,Sum.inl.injEq,Prod.mk.injEq,true_and,and_true] at eq
    have hh := congrArg Fin.val eq
    apply Fin.ext
    unfold idx at hh
    dsimp only at hh
    omega
  refine ⟨⟨fun _=>y,⟨d,inj⟩,fun _=>rfl,fun _=>star,?_,?_⟩⟩
  · intro j
    change u.origin (d j)=i
    unfold d
    split <;> rfl
  intro j
  change d j=.inl y ∨ ∃ k,u.toG k=send i (tone s) ∧ u.pt k=y ∧ d j=.inr (u.p k)
  unfold d
  split
  · exact .inl rfl
  next ne =>
    refine .inr ⟨⟨y,idx j ne⟩,?_,rfl,rfl⟩
    change (if u.tag ⟨i,x⟩=2 then
      (if (idx j ne).val<u.v i then B i else A i) else _) = _
    rw [if_pos star]
    cases s
    · rw [if_neg (show ¬(idx j ne).val<u.v i by simp [idx,offset];omega)]
      rfl
    rw [if_pos (show (idx j ne).val<u.v i by simp [idx,offset];simp [cap] at len;omega)]
    rfl

#print axioms marks
end
end RectangularH3.U2Jan.Relay.Plan
