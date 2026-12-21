import D8LargeRelationDonorEight1445
namespace RectangularH3.Case3aD8Gale.Retained1445
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def weightsR (t : I8) (e : Fin 57) : Nat :=
  (∑ r : Fin 8, paddedLargeU1445 r e * (L8 r t).toNat) % 1009
private def hr (t : I8) (e : Fin 57) (k : Fin 8) : Nat :=
  sharedHnat1422 t e k
private def rr (t : I8) (k : Fin 8) : Nat := if (finSumFinEquiv t).val=0 ∧ k=0 then 1 else 0
private def quotWords : Array Nat := #[0x18fd8a2d854f828d116fd0b5f4562a34c8,0x15810dc684c762d6b153f0b78857e42c75,0x1be98bc5c5cfe2dd01a220c0e048d63019,0x16450d1f466482e6219ac8cb9870c235b8,0x19148a95461b226a4176289dd849aa289e,0x1a498e7745d5e35f11b020b1d06f182f8c,0x14730af98472a25a315218ac2855303151,0x18178ba604fa62c6818c18c52857da2f28,0x14580a5cc57882d15156f8b3784f1832a4,0x1b288bf5461c23814184f8c64c66a03871,0x19668be4c62423263194d8b7805a122852,0x15a389ec05c982fb915ab8d1e05e7a29d5,0x15e28b4d06a1c2eab14c38c9c061422dee,0x155e8b3b85e50285f17c60c310498e2b4b,0x1ab88d7cc83ee43ed19d48e6707f7e303b,0x148b8a2c04a562d29134d8bd605c3c277c,0x17b18d0c85c58283f1c828c5685eb23443,0x1b628dac869dc322718d30de78793835fd,0x1c040b2e463062eea158a8bdfc5f4e3bca,0x1be68e8d8663a2d4817ce8cbd06f643b90,0x18580cfa057122f0816320b9f06dd83222,0x16200c21463d62d8c18388cfc868243390,0x183a895e45b8433a4185f0b8044d8a3655,0x19da0959862542fb715f209d7056c42959,0x1efa8c30075ec3d20186e0b6d86cc43655,0x1b790aa20527a310016008cbc8507232af,0x15240b69c5822277114f90a48450642de5,0x16d38a3f460bc28091a308a96c6ba0314e,0x1c968cdf0648031e319d30e8e4620632d3,0x14eb8bf3456ee2b4317e60da7456e43336,0x16fa8bce875702c4c17258a9e85c962957,0x19110d29460162a9918888b3a87b5c32df,0x17570a94c5a622a4b16988c5d04ac02afb,0x17b88b854691a2e1d210f0d6486580384c,0x16df0b834626838391ab60b7ac5e8e36c3,0x18938cd6062ee302417ec0bbf070583231,0x17310a91858742abf17df0bf78590a3232,0x18c80e0c85d14358419b38c5045ece362d,0x19830ae585802353a16458ac6070ee3653,0x16758cc545fde2b6617c18c31c5c9c3065,0x19dd8c4447e94351a1c5990728752634b4,0x17230e4a074242f0213e28c2b0643236a4,0x1dcb8bfd46c5a36ad1a790d7a058f83568,0x16680c1f05de6395c19328bd2860003c04,0x16080b54860702f1c176f0da2c6a562a87,0x17dd0dca8635c321317b20d02869082f60,0x172f8d6fc5cce33b117e20dfbc5fb03155,0x17468a32c55fc287d16ea0c9ac5ac0387c,0x1ce28e4c465063b3316cc0bb9857ae35e1,0x12080bca862362d5917dd89d4454362910,0x1f1c0c7206226320f1a330d7a85d882b31,0x1a058bf4852ac314017e38c89c66d0340a,0x160f8d6ec640e386f15570d0f062482e26,0x170f8b4745e5e3637150e0af485dc83264,0x13eb8a7d04ece2cc3122188f2850542530,0x1b428b2dc59f4307517858bb9859b4311d,0x1ad58eae0724e3e951eb80c34470a83927]
private def qr (t : I8) (k : Fin 8) : Nat :=
  ((quotWords[(finSumFinEquiv t).val]! >>> (17*k.val)) % 131072)
private def wr (t : I8) (e : Fin 57) := pack betaR1422 (List.ofFn (hr t e))
def Check (t : I8) : Prop :=
    (∑ e : Fin 57, weightsR t e * wr t e) =
      pack betaR1422 (List.ofFn (rr t)) + 1009*pack betaR1422 (List.ofFn (qr t))
private theorem hR (t : I8) (k : Fin 8)
    (hp : (∑ e : Fin 57, weightsR t e * wr t e) =
      pack betaR1422 (List.ofFn (rr t)) + 1009*pack betaR1422 (List.ofFn (qr t))) :
    (∑ e, (weightsR t e : ZMod 1009) * (hr t e k : ZMod 1009)) = (rr t k : ZMod 1009) := by
  apply zmod_product_row_of_exact_pack (B:=betaR1422) (p:=1009) (by decide)
    (weightsR t) (hr t) (rr t) (qr t)
  · intro j
    calc
      _ ≤ ∑ i : Fin 57, 1009*1009 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_of_lt (sharedHnat_bound1422 _ _ _))
      _ = 57*(1009*1009) := by simp
      _ < betaR1422 := by decide
  · intro j; unfold rr; split <;> decide
  · intro j
    have hq : qr t j < 131072 := Nat.mod_lt _ (by decide)
    change _ < 134217728
    unfold rr
    split <;> omega
  · exact hp

private theorem L8_nonnegative : ∀ r t, 0 ≤ L8 r t := by decide +kernel
private theorem cast_weightsR (t : I8) (e : Fin 57) :
    (weightsR t e : ZMod 1009) =
      ∑ r : Fin 8, (paddedLargeU1445 r e : ZMod 1009) * (L8 r t : ZMod 1009) := by
  have hc (i : Fin 8) : ((L8 i t).toNat : ZMod 1009) = (L8 i t : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ZMod 1009)) (Int.toNat_of_nonneg (L8_nonnegative i t))
  simp only [weightsR, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul, hc]


theorem checked_entry (t : I8) (k : Fin 8) (h : Check t) :
    (∑ r : Fin 8 × Fin 57, (paddedLargeU1445 r.1 r.2 : ZMod 1009) *
      galeReduced1422 L8 sharedH1422 r (t,k)) =
        (if (finSumFinEquiv t).val=0 ∧ k=0 then 1 else 0) := by
  change (∑ r : Fin 8 × Fin 57, (paddedLargeU1445 r.1 r.2 : ZMod 1009) *
    ((L8 r.1 t : ZMod 1009) * (hr t r.2 k : ZMod 1009))) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa only [cast_weightsR, rr, Finset.sum_mul, mul_assoc, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] using hR t k h

#print axioms checked_entry
end RectangularH3.Case3aD8Gale.Retained1445
