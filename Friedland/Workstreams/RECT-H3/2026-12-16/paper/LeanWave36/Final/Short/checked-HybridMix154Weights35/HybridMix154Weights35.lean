import OrbitZipFree35
import ZipMix10_154_155W35Layout

/-! The zipped code uses exactly the same first-, second- and third-axis
weights as the direct 251-orbit certificate, not an independently chosen
subspace of the same dimension. -/
namespace RectangularH3.OrbitFixed28.Five.Packed
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1048576

theorem eq_mixB35 : picked LM35.B 154 251 = weightB 10 154 251 := by
  have p : ∀ j : Fin 154, picked LM35.B 154 251 j = weightB 10 154 251 j := by
    decide +kernel
  exact funext p

theorem eq_mixC35 : picked LM35.C 155 251 = weightC 10 154 155 251 := by
  have p : ∀ k : Fin 155, picked LM35.C 155 251 k = weightC 10 154 155 251 k := by
    decide +kernel
  exact funext p

theorem from_zipped35 {d : Data} {h : Fin 251}
    (hc : sparse RM35 LM35 d 10 154 155 3 0 251 h.val = true) :
    HasBlock (weightA 10 251) (weightB 10 154 251) (weightC 10 154 155 251) 3 h F :=
  mixed_zip_of_sparse (l:=LM35) (d:=d) (h:=h) (by decide) (by decide)
    (by decide) eq_mixB35 eq_mixC35 hc

theorem from_reflected35 {d : Data} {h k : Fin 251}
    (hk : k+h = Anchor.Rev32.center 1 10 251+
      (Anchor.Rev32.center 10 154 251+Anchor.Rev32.center (10*154) 155 251))
    (hc : sparse RM35 LM35 d 10 154 155 3 0 251 k.val = true) :
    HasBlock (weightA 10 251) (weightB 10 154 251) (weightC 10 154 155 251) 3 h F :=
  Anchor.Rev32.reverseMixed (k:=k) hk (from_zipped35 (h:=k) hc)

#print axioms eq_mixB35
#print axioms eq_mixC35
#print axioms from_zipped35
#print axioms from_reflected35
end RectangularH3.OrbitFixed28.Five.Packed
