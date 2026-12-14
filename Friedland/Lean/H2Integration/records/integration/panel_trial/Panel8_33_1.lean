import PanelBase
import Product8_33_1_border
import Product8_33_1_center
import Units82

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel8_33_1
open Matrix LiteralParameterGlue HeadCoreFiniteKernel _root_.Friedland.Word.Numeric
set_option maxRecDepth 28000
set_option maxHeartbeats 28000000
def data : Array ℕ := #[
0x1c70c864854f615b936438b5abdb3aeefa8e5335f2a57,
0xae4765807daecd825e786492c43a686d789d9542dbb20,
0xf71165f88c36369c3c31a5611e120a7b118f8c219793a,
0x8847d498ff2814906b206a7706956f4cde3918f2a05eb,
0x2b69e7a244a327ada08ec3f96e5a6c0589dd39a297feb,
0xe2a987ee7dd5c55d9154c40af75a2069b80ab9a4f1593,
0x76f1a16acb4e716b7d8538e064e9cbfbe0bfa8956459f,
0x23114ef05a8d72346c0679f65f5775aedcbee5275ef51,
0xa71d4cdc00000ecad6c90000000000000000000000001]
def C := readFactors 8 3 1 data
def S : Array ℕ := #[
0x8d96acbc4e7079d85a9a48a14b2f4186731b6695286f5e48379c03f35373a9e196cfb03dd58cdda232618859785bdd79d74ffa9d2900864f82e79a6821e9b10b76824cd7125a0fa0edc8de9522133b9bda03f6990b74e38511ad,
0x376d70a28389dcfa8806f8020dfec3e142dc0a201a9e264c9f6ffa12c74d6f892279c2454b8e75b35ef77967a9b3ad58954a35b7bcc8539f113b5fa7900ad4f5705df8b69b9e3b378b27ea3b155f0f76cfde58b29f74de173f62,
0xab18c404a5511d02b172670679f770f889d9df9cf7b44a6265de3535280a944af79eb297f5d9daab2b971b19e9d0f1e84a33e823948474dbcdb72670cdc61a17d0225ae66e5d52a7ab61172f4bd599fada72480edc1f82354af3,
0xb84e77bacde05dc2bd0e00f0109194dba4ba1547680c2fa1dc4f4cb7b82d522e35580cac0620e7db2c91ad0cc0aa2939192819e3d481c7b6bbd556a86a3e004447b5fa70ca966f2175b24c6daff24a63caae481310a775694b5b]
def p : Fin 128 → LiteralParameterGlue.LE 8 3 1 :=
  let z : Array (LiteralParameterGlue.LE 8 3 1) := #[
    .inl (0,.inl 0),
    .inl (0,.inr (.inr (.inl 1))),
    .inl (0,.inr (.inr (.inr 0))),
    .inl (0,.inr (.inr (.inr 1))),
    .inl (0,.inr (.inr (.inr 2))),
    .inl (0,.inr (.inl (.inl 1))),
    .inl (1,.inl 0),
    .inl (1,.inr (.inr (.inl 1))),
    .inl (1,.inr (.inr (.inr 0))),
    .inl (1,.inr (.inr (.inr 1))),
    .inl (1,.inr (.inl (.inl 1))),
    .inl (0,.inr (.inl (.inr 0))),
    .inl (0,.inr (.inl (.inr 1))),
    .inl (1,.inr (.inl (.inr 0))),
    .inl (1,.inr (.inl (.inr 1))),
    .inl (0,.inr (.inl (.inr 2))),
    .inl (1,.inl 1),
    .inl (0,.inl 1),
    .inl (2,.inl 0),
    .inl (2,.inr (.inr (.inl 1))),
    .inl (2,.inr (.inr (.inr 0))),
    .inl (1,.inr (.inl (.inr 2))),
    .inl (1,.inr (.inr (.inr 2))),
    .inl (2,.inl 1),
    .inl (3,.inl 0),
    .inl (3,.inr (.inr (.inl 1))),
    .inl (2,.inr (.inl (.inl 1))),
    .inl (2,.inr (.inl (.inr 0))),
    .inl (2,.inr (.inl (.inr 1))),
    .inl (3,.inl 1),
    .inl (2,.inr (.inl (.inr 2))),
    .inl (3,.inr (.inl (.inl 1))),
    .inl (1,.inl 2),
    .inl (2,.inl 2),
    .inl (2,.inr (.inr (.inr 1))),
    .inl (3,.inl 2),
    .inl (4,.inl 0),
    .inl (2,.inr (.inr (.inr 2))),
    .inl (3,.inr (.inl (.inr 0))),
    .inl (3,.inr (.inl (.inr 1))),
    .inl (3,.inr (.inl (.inr 2))),
    .inl (4,.inl 1),
    .inl (0,.inl 2),
    .inl (3,.inr (.inr (.inr 0))),
    .inl (3,.inr (.inr (.inr 1))),
    .inl (3,.inr (.inr (.inr 2))),
    .inl (4,.inl 2),
    .inl (4,.inr (.inl (.inl 1))),
    .inl (2,.inl 3),
    .inl (3,.inl 3),
    .inl (0,.inl 3),
    .inl (1,.inl 3),
    .inl (4,.inl 3),
    .inl (4,.inr (.inl (.inr 0))),
    .inl (4,.inr (.inl (.inr 1))),
    .inl (4,.inr (.inl (.inr 2))),
    .inl (4,.inr (.inr (.inl 1))),
    .inl (4,.inr (.inr (.inr 0))),
    .inl (4,.inr (.inr (.inr 1))),
    .inl (4,.inr (.inr (.inr 2))),
    .inl (5,.inl 0),
    .inl (5,.inl 1),
    .inl (5,.inl 2),
    .inl (5,.inr (.inl (.inl 1))),
    .inl (2,.inl 4),
    .inl (3,.inl 4),
    .inl (4,.inl 4),
    .inl (0,.inl 4),
    .inl (5,.inl 3),
    .inl (5,.inl 4),
    .inl (1,.inl 4),
    .inl (5,.inr (.inl (.inr 0))),
    .inl (5,.inr (.inl (.inr 1))),
    .inl (5,.inr (.inl (.inr 2))),
    .inl (5,.inr (.inr (.inl 1))),
    .inl (5,.inr (.inr (.inr 0))),
    .inl (5,.inr (.inr (.inr 1))),
    .inl (5,.inr (.inr (.inr 2))),
    .inl (6,.inl 0),
    .inl (6,.inl 1),
    .inl (1,.inl 5),
    .inl (0,.inl 5),
    .inl (4,.inl 5),
    .inl (5,.inl 5),
    .inl (2,.inl 5),
    .inl (3,.inl 5),
    .inl (6,.inl 2),
    .inl (6,.inl 3),
    .inl (6,.inl 4),
    .inl (6,.inl 5),
    .inl (6,.inr (.inl (.inl 1))),
    .inl (6,.inr (.inl (.inr 0))),
    .inl (6,.inr (.inl (.inr 1))),
    .inl (6,.inr (.inl (.inr 2))),
    .inl (6,.inr (.inr (.inl 1))),
    .inl (6,.inr (.inr (.inr 0))),
    .inl (0,.inl 6),
    .inl (5,.inl 6),
    .inl (4,.inl 6),
    .inl (6,.inl 6),
    .inl (3,.inl 6),
    .inl (1,.inl 6),
    .inl (2,.inl 6),
    .inl (6,.inr (.inr (.inr 1))),
    .inl (6,.inr (.inr (.inr 2))),
    .inl (7,.inl 0),
    .inl (7,.inl 1),
    .inl (7,.inl 2),
    .inl (7,.inl 3),
    .inl (7,.inl 4),
    .inl (7,.inl 5),
    .inl (7,.inl 6),
    .inl (1,.inl 7),
    .inl (2,.inl 7),
    .inl (3,.inl 7),
    .inl (4,.inl 7),
    .inl (5,.inl 7),
    .inl (6,.inl 7),
    .inl (0,.inl 7),
    .inl (7,.inl 7),
    .inl (7,.inr (.inl (.inl 1))),
    .inl (7,.inr (.inr (.inl 1))),
    .inl (7,.inr (.inl (.inr 0))),
    .inl (7,.inr (.inr (.inr 0))),
    .inl (7,.inr (.inl (.inr 1))),
    .inl (7,.inr (.inr (.inr 1))),
    .inl (7,.inr (.inl (.inr 2))),
    .inl (7,.inr (.inr (.inr 2)))]
  fun i => z[i.val]?.getD (.inl (0,.inl 0))
def j : Fin 4 → LiteralParameterGlue.LE 8 3 1 :=
  let z : Array (LiteralParameterGlue.LE 8 3 1) := #[
    .inr (0,.inl 0),
    .inr (0,.inl 1),
    .inr (0,.inr 0),
    .inr (0,.inr 1)]
  fun i => z[i.val]?.getD (.inr (0,.inl 0))

theorem factors_ok : C=gathered (a:=8) (k:=1) 3 20342434 (1:Fin 2) (by decide) := by
  apply values_equal
  · rintro (t|t) l <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel

theorem panel_ok :
    let D:=input 8 15 3 1 2 20342434 (by decide) (by decide)
    let M:=localMatrix D (rep (n:=2) (by decide) (1:Fin 2))
    LocalProducts (border (b:=128) (c:=72) M) (center (b:=128) (c:=72) M)
      (fun i => leCode (p i)) (fun i => leCode (j i)) (rectangle 4 72 S) := by
  refine panel_certificate (a:=8) (h:=3) (k:=1) (q:=15) (r:=4) (n:=2) 20342434 (by decide) (by decide) (by decide)
    (1:Fin 2) (by decide) (by decide) p j C factors_ok
    S c8_33_b1A c8_33_b1X Product8_33_1_border.a Product8_33_1_border.x Product8_33_1_center.x
      Product8_33_1_border.y Product8_33_1_center.y ?_ ?_ ?_ ?_ ?_ c8_33_b1
      Product8_33_1_border.proof Product8_33_1_center.proof
  all_goals
    unfold RowsAgree
    decide +kernel
#print axioms factors_ok
#print axioms panel_ok
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel8_33_1
