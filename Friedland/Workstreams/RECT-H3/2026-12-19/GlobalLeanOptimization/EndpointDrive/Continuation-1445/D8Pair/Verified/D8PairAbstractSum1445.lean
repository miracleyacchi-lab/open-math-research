import D8GalePairFast1422
namespace RectangularH3.Case3aD8Gale

theorem verified_split_terms1445 {m n : Nat} (f : Fin (m+n) → Nat)
    (a b c : Nat)
    (ha : (List.ofFn (fun k : Fin m => f (k.castLE (Nat.le_add_right m n)))).sum = a)
    (hb : (List.ofFn (fun k : Fin n => f (k.natAdd m))).sum = b)
    (hc : a+b=c) : (List.ofFn f).sum = c := by
  rw [List.ofFn_add, List.sum_append, ha, hb, hc]

theorem verified_four_terms1445 (f : Fin 437 → Nat) (a b c d e : Nat)
    (ha : (List.ofFn (fun k : Fin 109 => f (k.castLE (by decide)))).sum = a)
    (hb : (List.ofFn (fun k : Fin 109 => f ((k.castLE (show 109 ≤ 328 by decide)).natAdd 109))).sum = b)
    (hc : (List.ofFn (fun k : Fin 109 => f (((k.castLE (show 109 ≤ 219 by decide)).natAdd 109).natAdd 109))).sum = c)
    (hd : (List.ofFn (fun k : Fin 110 => f (((k.natAdd 109).natAdd 109).natAdd 109))).sum = d)
    (he : a + (b + (c + d)) = e) : (List.ofFn f).sum = e := by
  have h2 : (List.ofFn (fun j : Fin 219 => f ((j.natAdd 109).natAdd 109))).sum = c+d :=
    verified_split_terms1445 (m:=109) (n:=110) _ c d _ hc hd rfl
  have h1 : (List.ofFn (fun j : Fin 328 => f (j.natAdd 109))).sum = b+(c+d) :=
    verified_split_terms1445 (m:=109) (n:=219) _ b _ _ hb h2 rfl
  exact verified_split_terms1445 (m:=109) (n:=328) f a _ e ha h1 he

#print axioms verified_split_terms1445
#print axioms verified_four_terms1445
end RectangularH3.Case3aD8Gale
