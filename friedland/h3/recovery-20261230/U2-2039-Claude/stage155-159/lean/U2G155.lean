import U2G153
import U2G154
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}
namespace Raw
variable {D:Raw}

abbrev Forms (D:Raw):=Fin D.T→Fin D.b→Fin D.a→F
def onPts (o:D.OK) (Z:D.Forms) (s:Fin D.T) (l:Fin D.n):F:=Z s (pt o l).1 (pt o l).2

theorem project155 (o:D.OK) (Z:D.Forms)
    (off:∀s (v:Fin D.b × Fin D.a),v∉Set.range (pt o)→Z s v.1 v.2=0)
    (s:Fin D.T) {p:Nat} (hp:p<D.height):
    dot (onPts o Z s) (D.A s.val) p=
       ∑j:Fin D.b,bit (D.cb s.val p j.val)*∑i:Fin D.a,bit (D.ca s.val p i.val)*Z s j i:=by
  let H (v:Fin D.b × Fin D.a):F:=
     bit (D.cb s.val p v.1.val)*(bit (D.ca s.val p v.2.val)*Z s v.1 v.2)
  refine Eq.trans (b:=∑v,H v) ?_ ?_
  · apply Fintype.sum_of_injective (pt o) (inj154 o)
    · intro v hv
      simp [H,off s v hv]
    intro l
    rw [line154 o s hp l,mul_assoc]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [H,Finset.mul_sum]

theorem delta155 {n:Nat} (u:Fin n) (f:Fin n→F):
    ∑j:Fin n,bit (decide (j.val=u.val))*f j=f u:=by
  rw [Finset.sum_eq_single u]
  · simp
  · intro j _ ne
    simp [show j.val≠u.val from fun e=>ne (Fin.ext e)]
  simp

theorem back155 (o:D.OK) (Z:D.Forms)
    (off:∀s (v:Fin D.b × Fin D.a),v∉Set.range (pt o)→Z s v.1 v.2=0)
    (base:∀s (t:Fin D.T),∑j:Fin D.b,bit ((D.Y t.val).testBit j.val)*
      ∑i:Fin D.a,bit ((D.X t.val).testBit i.val)*Z s j i=0)
    (armA:∀(s:Fin D.T) i,∑j:Fin D.b,bit ((D.Y s.val).testBit j.val)*Z s j i=0)
    (armB:∀(s:Fin D.T) j,∑i:Fin D.a,bit ((D.X s.val).testBit i.val)*Z s j i=0)
    (common:∀(g:Fin D.k) j i,∑s:Fin D.T,bit (D.gb g.val s.val)*Z s j i=0)
    (s:Fin D.T):Z s=0:=by
  have loc (u:Fin D.T) (p:Nat) (hp:p<D.height):
      dot (onPts o Z u) (D.A u.val) p=0:=by
    rw [project155 o Z off u hp]
    by_cases h:p<D.T
    · simp only [ca,cb,if_pos h]
      exact base u ⟨p,h⟩
    simp only [ca,cb,if_neg h]
    by_cases e:p<D.T+D.a
    · simp only [if_pos e]
      let i:Fin D.a:=⟨p-D.T,by omega⟩
      have q (j:Fin D.b):∑v:Fin D.a,bit (decide (v.val=p-D.T))*Z u j v=Z u j i:=
        delta155 i (Z u j)
      simp_rw [q]
      exact armA u i
    simp only [if_neg e]
    unfold height at hp
    let j:Fin D.b:=⟨p-(D.T+D.a),by omega⟩
    exact (delta155 j (fun k=>∑i:Fin D.a,bit ((D.X u.val).testBit i.val)*Z u k i)).trans (armB u j)
  funext j i
  by_cases h:(j,i)∈Set.range (pt o)
  · obtain ⟨l,hl⟩:=h
    have eq:=certified153 o (onPts o Z) loc (fun g v=>common g (pt o v).1 (pt o v).2) s l
    unfold onPts at eq
    rw [hl] at eq
    exact eq
  exact off s (j,i) h

#print axioms back155
end Raw
end RectangularH3.U2Jan.Binary
