import U2G151
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}
namespace Raw
variable {D:Raw}

theorem column (s t:Fin D.T) (p l:Fin D.d):
    s.val*D.d+p.val=t.val*D.d+l.val ↔ s=t ∧ p=l:=by
  rw [←prodval,←prodval,←Fin.ext_iff,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

theorem tile152 (o:D.OK) (s t:Fin D.T) (l:Fin D.d) (i:Fin D.n):
    bit (rc D.W (D.tile s.val) i.val (t.val*D.d+l.val))=
      if s=t then bit (rc D.n (D.R t.val) i.val (sel o t l).val) else 0:=by
  have col (p:Fin D.d):D.addr s.val p.val<D.n:=(sel o s p).isLt
  have eq (p:Fin D.d):
      bit (rc D.W (flags D.n D.W (D.wide s.val >>> D.addr s.val p.val)*2^(s.val*D.d+p.val))
        i.val (t.val*D.d+l.val))=
      if p=l then (if s=t then bit (rc D.n (D.R t.val) i.val (sel o t l).val) else 0) else 0:=by
    have ts:t.val*D.d+l.val<D.W:=prodlt t l
    have sp:s.val*D.d+p.val<D.W:=prodlt s p
    rw [relay i.isLt ts sp,wide,pack_in _ i.isLt (Nat.lt_of_lt_of_le (col p) o.hw),row_read (col p)]
    by_cases e:p=l
    · subst p
      by_cases h:s=t
      · subst t
        rw [if_pos rfl,if_pos rfl,if_pos rfl];rfl
      rw [if_neg (fun u=>h ((column s t l l).mp u).1),if_pos rfl,if_neg h]
    rw [if_neg (fun u=>e ((column s t p l).mp u).2),if_neg e]
  rw [tile,sumrc,Finset.sum_congr rfl (fun p _=>eq p)]
  simp

theorem layer152 (o:D.OK) (g:Fin D.k) (i:Fin D.n) (t:Fin D.T) (l:Fin D.d):
    bit (rc D.W (D.layer g.val) i.val (t.val*D.d+l.val))=
      bit (D.gb g.val t.val)*bit (rc D.n (D.R t.val) i.val (sel o t l).val):=by
  rw [layer,sumrc,Finset.sum_eq_single t]
  · cases eq:D.gb g.val t.val
    · simp [rc]
    simp [tile152 o]
  · intro s _ hs
    split
    · rw [tile152 o,if_neg hs]
    simp [rc]
  simp

theorem whole152 (o:D.OK) (g:Fin D.k) (i:Fin D.n) (t:Fin D.T) (l:Fin D.d):
    bit (rc D.W D.whole (g.val*D.n+i.val) (t.val*D.d+l.val))=
      bit (D.gb g.val t.val)*bit (rc D.n (D.R t.val) i.val (sel o t l).val):=by
  have h:t.val*D.d+l.val<D.W:=prodlt t l
  have lt:i.val*D.W+(t.val*D.d+l.val)<D.n*D.W:=
    prodlt i (⟨_,h⟩:Fin D.W)
  rw [←layer152 o g i t l]
  have eq:=pack_in D.layer g.isLt lt
  unfold rc at *
  rw [whole,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,eq]

#print axioms whole152
end Raw
end RectangularH3.U2Jan.Binary
