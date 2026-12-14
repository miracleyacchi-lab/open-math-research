import FastRows
/-! A 4a by 4a cross block in the ordering of the archived witnesses.
Only ordinary natural number arithmetic is needed in a row certificate. -/
namespace Friedland.Word.Multiplication.Direct
variable {n : ℕ}
noncomputable section

def packedEntry (d : ℕ → ℕ) (a h b c r j : ℕ) : ℕ :=
  if r%4 < 2 then
    if r%4 = j%2 then
      d ((b*a+r/4)*(a+2*(h+2))+j/4) * d ((b*a+r/4)*(a+2*(h+2))+a+(j%4)/2)
    else 0
  else
    if r%4-2 = (j%4)/2 then
      d ((c*a+r/4)*(a+2*(h+2))+j/4) * d ((c*a+r/4)*(a+2*(h+2))+a+h+2+j%2)
    else 0

def fastTest (d : ℕ → ℕ) (a h b c r : ℕ) (v : ℕ → ℕ) : Bool :=
  let n := a*4
  let z := 1008*B^r + accumulate (fun j =>
    let e := packedEntry d a h b c r j % 1009
    if e=0 then 0 else e*(v j &&& repeatWord 1023 n)) n
  decide (z=1009*((z/1009) &&& repeatWord (2^29-1) n))

theorem fastTest_sound (d : ℕ → ℕ) (a h b c : ℕ) (v : ℕ → ℕ)
    (A : M (a*4))
    (ha : ∀ i j,A i j = (packedEntry d a h b c i j : F)) (i : Fin (a*4))
    (test : fastTest d a h b c i v=true) :
    ok A (fun j => v j) i=true := by
  rw [← quick_eq]
  unfold quick fastTest at *
  have hs : accumulate (sparseTerm A (fun j => v j) i) (a*4) =
      accumulate (fun j =>
        let e := packedEntry d a h b c i j % 1009
        if e=0 then 0 else e*(v j &&& repeatWord 1023 (a*4))) (a*4) := by
    rw [accumulation,accumulation]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [sparseTerm,dif_pos hj',ha,ZMod.val_natCast]
  rw [hs]
  exact test
#print axioms fastTest_sound
end
end Friedland.Word.Multiplication.Direct
