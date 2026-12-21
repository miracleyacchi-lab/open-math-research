import D8CoordData1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
private def pts : Nat := 0x2d7448837184b53a1684d91bbd0e1ef56d9989825e8edf556973a64963e057775368a7435b28b320f7d39bc0d6996b15215879e8e7636b3328c3f9c86fed7369731649ec5a13ecefeaf4a509805812f2e2a79157dab4f245026c2f92176b81729f490ab79afcadba408428073297a8fbe1d6c45ba4107bad05b257113a9a01a00f6f83a7c6dceb33f92c2de2bd519bcaa3b037b3a59ea84da390267269006619067b3bfd2e2ee3579ec25aabb509b4a639027433982b453a691a80399647e320c02fd7dee26772183bb5729f429aca2370e80bd1b4cd602cd4c8c3f9c8ca58188902feae870f6d9cc7e0aeb5ba0cd24f1a803cdcccc5fac94a983f1c4ae4a1808c2c09ee73f85b5d463ae967a6d0267268cc31fef272b617c97451f4e063248bc44150476f83b4d3e6b0173b35327f2585bc5aeca5eac14696449f0c455240ec5c210a01fcfc0d9e9b338cbfdcacb589f4922f0a7ebc1c6d65e2bd4495441b8c254238e84006f373365a5cc62efd71b24f661238b425f8ef7135590bb572510e7a3694c8c390f817b1cbdf6c74997bedc2c756a4cbe450877385a8c75d28126863617ca4381587823e4ebf2b7ba3cb626df62aad22772e8a41df4d3632b10a7835978a2441b8742003f1f5b93a2c45eec354a3cea5b13833e5d8df6931570ab4f244ee6a2e90c6c290780bc5d5e46ef5da1c3db6c153a34e6591282b79a2aa4e9d8d25c279086a280d83803e1ea71f5b93c35e6bf52a2ce23d047bba9bad061ad9529c47a08b64e208d04e1a
private def ipt : Nat := 0x2f75ea0c9393c066abf4e742b8e4397aaed03a507756df5e9139958701bbcd73b723836ff6cae481c8aa370d5e2b73f91415d2ccd723ce3951b612ef5aed48608e865ab51d9eca0d43376acf67a30373b29588d381506983bad627d20e439992ab461bf278d0c5d3c93d8fc0b7cc855698dc531985ee7579e47b8ee563aa5179d296302d72f1cee3b0172319508a36e486582f6d5bb1d08038d8aa7449b0a2310adc6ab3a8e71b7ac4d6a20d65018052e1549cf3dfee2daeb10e6a278bc27ecf14e236fe70b0d4da5349385c12b7d4e6f1a7eef368a5431a09a2dc0dbaa5368cbf1c0c2522173991c5846db519ac61f7bb60a8f4867260b301ebf0cd39cfa6fb0144843312c5610b654267177cee97ea1d1994958a07dafc1328b3e1bcbe5020f3649c483ad54febc55efb95ea7d059a240a81beaefcc79af66eaf13c813211c520cb4d3a6114e2b73669d4018c8d8805fa69b2f89bd5b6bb4e1ff3245c382bd14c9744b88da5d26f4462220a01368a5cb623c36cae7567ecc10c4e08b3d2bad107a361709a3ee5c858603d9a932ce63cdaeb74c9f0c390c281acb4895c3de4d6d926342602089affe7a3caa1cf1dc2d92e7b2f9004b7eb277a53cb783556baa3d1787e2402f9a8d2886f09a8b44b1e4bb8f11812c7ddeac31ded359a57405c1f0880762a2f5395c1692c928782d8f44202b0d124f0b7734763a93be58782000f97b926853b5a0b1499d8b58e0f802c14392c25d8cfd86a0ea591d87afb5fa174e10eb672c1259f2c0e83b7c
private def tags : Nat := 0x30178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200bf5f6f97bbd5e6f177da6cf65b1d86bf5dadd66af55a9d469f4da5d268f45a1d067f3d9dce66f3599cc65f2d95ca64f2591c863f1d8dc662f1589c461f0d85c260f0581c05feed75ba5cee571b85bedd6db65aed569b459ecd65b258ec561b057ebd5dae56eb559ac55ead55aa54ea551a853e9d4da652e9549a451e8d45a250e8541a04fe7d3d9e4ee75399c4de6d359a4ce6531984be5d2d964ae55299449e4d259248e45219047e3d1d8e46e35198c45e2d158a44e25118843e1d0d8642e15098441e0d058240e0501803fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad562ad54a95429d4ca55228d44a15027d3c9d4e26d34994c25d2c954a24d24914823d1c8d4622d14894421d0c854220d0481401fcfc7d3e1ecf4793c1dcec753a1cce471381bcdc6d361acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431
private def itags : Nat := 0x17bbd5e6f177bb5d6e973b95c6e16fb75b6d96bb55a6d167b3596c963b1586c15faf576b95bad566b157ab556a953a9546a14fa7536994ba55269147a360f0581c05fefd7dbe5168943a1506813f9f4f6793b9d4e671379b4d66933994c6612f974b6592b954a6512793496492391486411f8f476391b8d46631178b456291389446210f87436190b8542611078341609038140600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558ab552a550a75329548a351285409f4f275389b4d26530974b255289349245208f47235188b45225108743215088341205007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b0502410070301408030100401b4d9ecb63b0d7ebb5bacd5eab53a8d3e9b4ba4d1e8b43a0cfe7b3b9ccde6b3398cbe5b2b94c9e4b2390c7e3b1b8cc5e2b1388c3e1b0b84
private def fwd (i : Fin 494) : Fin 494 := ⟨((pts >>> (9*i.val)) % 512) % 494, Nat.mod_lt _ (by decide)⟩
private def bwd (i : Fin 494) : Fin 494 := ⟨((ipt >>> (9*i.val)) % 512) % 494, Nat.mod_lt _ (by decide)⟩
private theorem left : ∀ i, bwd (fwd i) = i := by decide +kernel
private theorem right : ∀ i, fwd (bwd i) = i := by decide +kernel
def e : Fin 380 ⊕ Fin 114 ≃ Fin 38 × Fin 13 :=
  finSumFinEquiv.trans ((Equiv.mk fwd bwd left right).trans (finProdFinEquiv (m := 38) (n := 13)).symm)
private def fTag (i : Fin 437) : Fin 437 := ⟨((tags >>> (9*i.val)) % 512) % 437, Nat.mod_lt _ (by decide)⟩
private def gTag (i : Fin 437) : Fin 437 := ⟨((itags >>> (9*i.val)) % 512) % 437, Nat.mod_lt _ (by decide)⟩
private theorem leftTag : ∀ i, gTag (fTag i) = i := by decide +kernel
private theorem rightTag : ∀ i, fTag (gTag i) = i := by decide +kernel
def labelEquiv : Fin 380 ⊕ Fin 57 ≃ Fin 437 :=
  finSumFinEquiv.trans (Equiv.mk fTag gTag leftTag rightTag)
theorem retained_cell1458 : ∀ w : Fin 114, e (.inr w) = cell w := by decide +kernel
def rawX : Fin 380 ⊕ Fin 57 → Fin 13 → ℤ
  | .inl q, i => if i = (e (.inl q)).2 then 1 else 0
  | .inr s, i => x s i
def rawY : Fin 380 ⊕ Fin 57 → Fin 38 → ℤ
  | .inl q, j => if j = (e (.inl q)).1 then 1 else 0
  | .inr s, j => y s j
theorem raw_coordinate_zeros1458
    (V : Fin 38 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 rawX rawY V) :
    ∀ q, V (e (.inl q)).1 (e (.inl q)).2 = 0 := by
  refine RectangularH3.Gale.pair_zero_on_coordinate_complement1458 e
    (fun r p => rawX r p.1 * rawY r p.2) ?_ rawX rawY (fun _ _ _ => rfl) V hv
  intro q i j
  simp only [rawX,rawY]
  split_ifs <;> simp_all
theorem raw_pair_restriction1458
    (V : Fin 38 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 rawX rawY V) :
    Matrix.mulVec (physical : Matrix (Fin 57) (Fin 114) (ZMod 1009))
      (fun w => V (cell w).1 (cell w).2) = 0 := by
  have h := RectangularH3.Gale.pair_zero_on_support1458 e rawX rawY V hv
    (raw_coordinate_zeros1458 V hv)
  have hm :
      (fun (s : Fin 57) (w : Fin 114) => (rawY (.inr s) (e (.inr w)).1 : ZMod 1009) *
        (rawX (.inr s) (e (.inr w)).2 : ZMod 1009) : Matrix (Fin 57) (Fin 114) (ZMod 1009))
      = physical := by
    funext s w
    rw [retained_cell1458]
    simp [rawY,rawX,physical]
  rw [hm] at h
  simpa only [retained_cell1458] using h
def actualX (t : Fin 437) := rawX (labelEquiv.symm t)
def actualY (t : Fin 437) := rawY (labelEquiv.symm t)
#print axioms raw_pair_restriction1458

end RectangularH3.D8Coordinate1522
