import PanelBase
import Product8_33_0_border
import Product8_33_0_center
import Units81

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel8_33_0
open Matrix LiteralParameterGlue HeadCoreFiniteKernel _root_.Friedland.Word.Numeric
set_option maxRecDepth 28000
set_option maxHeartbeats 28000000
def data : Array ℕ := #[
0x4b0f36d90caf955dfe0cdf5062c7ef7aa20be184502f,
0x76890c747341e40185afe4f8d5406c17504e3068e5a6c,
0xa6b5a9ef150ad50701e3b18a67d7367c6948722725f74,
0x277686bf56bbc5fe17dc738d57ab39703c444cce29048,
0x29ce625b07dc6e0de228b558bdc53750cf700426bdc0d,
0xe52d75de252daf5b59dc59f32a4f038abaa291739b742,
0x589a1100302ed26a92630bc6993b0b2fa1795e3360230,
0xe0b2883c0a874d5b256987e349d7b32b32dec760e52ed,
0xa71d4cdc00000ecad6c90000000000000000000000001]
def C := readFactors 8 3 1 data
def S : Array ℕ := #[
0xce8f81c6a841aca7c27b69b57cf68b22e1ec8ef31cc068c766cc2763f83ca4e7e031318e364d1a9aa38df345d9a01942c1512748451cadf376b0348f3e945078c3f12049c1167ed0435f1a554e3b9cea968beed077c8d49bf0f2,
0x3b8fd085654689b86def0f64509858c687f57e262845236ae8af443d640a879ee186642718d8168f74ea0501fc5462b3c9b9aef94cbed78b08d637a93ebc273a33e8e47c7567ee2d54f818cf10bed5bc6255a6e56e27d189b2f9,
0xc32b9dd761e8ab59482ea86bd56ac289fcea7c2d596ee1c2b3f9cfc8e142d877f52be72a2e4351ec29768500ded895d57ce2f7295b51eb744c8e4735733c4ad21720e1278c5c413487239e30a2322a0ee5f6860ed5ed782dd1a6,
0x9facbb4e91bc194f9ad059995f60d103f2c9ae4bc1fd6a8afd19d0a488264018e05a5975d2c7974b856673848eadd8ad8242e5187e85ad48f44efe9c5fbd6f57e79eb89daedff988bd85459d962f766deb5541f65d81465507ea]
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
    .inl (2,.inr (.inr (.inr 0))),
    .inl (2,.inr (.inr (.inl 1))),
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
    .inl (1,.inl 4),
    .inl (5,.inl 3),
    .inl (5,.inl 4),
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
    .inl (4,.inl 5),
    .inl (5,.inl 5),
    .inl (0,.inl 5),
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
    .inl (6,.inl 6),
    .inl (4,.inl 6),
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
    .inl (0,.inl 7),
    .inl (3,.inl 7),
    .inl (4,.inl 7),
    .inl (2,.inl 7),
    .inl (6,.inl 7),
    .inl (5,.inl 7),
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

theorem factors_ok : C=gathered (a:=8) (k:=1) 3 20342434 (0:Fin 2) (by decide) := by
  apply values_equal
  · rintro (t|t) l <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel

theorem panel_ok :
    let D:=input 8 15 3 1 2 20342434 (by decide) (by decide)
    let M:=localMatrix D (rep (n:=2) (by decide) (0:Fin 2))
    LocalProducts (border (b:=128) (c:=72) M) (center (b:=128) (c:=72) M)
      (fun i => leCode (p i)) (fun i => leCode (j i)) (rectangle 4 72 S) := by
  refine panel_certificate (a:=8) (h:=3) (k:=1) (q:=15) (r:=4) (n:=2) 20342434 (by decide) (by decide) (by decide)
    (0:Fin 2) (by decide) (by decide) p j C factors_ok
    S c8_33_b0A c8_33_b0X Product8_33_0_border.a Product8_33_0_border.x Product8_33_0_center.x
      Product8_33_0_border.y Product8_33_0_center.y ?_ ?_ ?_ ?_ ?_ c8_33_b0
      Product8_33_0_border.proof Product8_33_0_center.proof
  all_goals
    unfold RowsAgree
    decide +kernel
#print axioms factors_ok
#print axioms panel_ok
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel8_33_0
