import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 4) : Fin 12 := ⟨4+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0xf8da6e3d39f7e8c14b1922c3877f3169559f5b5356f9759bd21ba498faabb13e0a9e2fb95051653bbdfbf290481c47a7a6f0b6e1cc2f5ac37d115483d546cada9c27f491027c97,0x34de717c0c2a1a6a099f129404f161e6d23ee3fbcc0c6cd1131d3f99b441aab74ace944fbd1abe9ca510ab837b5226bf8addc971b224684c11fb78b04ec4e90fceebae9139f3f67,0x1d71522a8b5e4a4a223f070e161e0717d53beec35615fd124fedf74cf8c5b2d3ef347c3c9b1486376d36c096582cc2920ca1c254f873092bce5be87cdfcee5501f0ffee1a48bc91,0x69bc6715576b64812aea2c529cc27fc7bd05cc6a86b36233dc24d8a3433ca80d5cbeba405e02a3337a364b26fecc1e230137519aa9af9f655e1f35ac947b6249aa55bb8d6258d5]
private def qw : Array Nat := #[0x25252be2217c250e2ab425852aec208e1f0828c12b24284d2b51266e235a242627d02b9327502aa71e3f30ea263323762d8c2d492c7228da279e25aa246d23642dcc21dc30482ac62ba727e91f9d2a322cfc25a02bef276c2a672a9627da27902305313d2583201d25f323591ba431581f2c,0x29622d0f309f297a272e248627a624ff251626632a77223e238c237e24242229280e234923d12e662a39250d257e232427f42d992919280728a92d7528612872208127a5267129a22a1722a826ba2f10239225f92f2824ae2f7224f6275623ec2bc82bc42a3a27292070291025ee228f2ae1,0x1f052bd8268824c826de25f129c52d2725f129702b122b8b316a24bc2c0f21401ed6263d2976279b20f12efe2c4c2db522e52098288e2a1f2838276f26f2283b2b0723c930712a5f27ee2ecf298f16a02963283a2aab28de266826ff27fa247a1e6c2a94240f2c2830812a192c80203b26da,0x2b572b122401294d2bea25562ed8290e2a631d1a23c628b3248d2af51ea72a6f290e254026d6236029e62c9f2d5a2839290123842c69278725f7224f2cc9257f24c32b5727132cbf2ab52aa72cb323a323ad292e28032abb2513237225d226802bb126e9296d2e352b6b2bdd21542bd2273f]
def armX377Result4to81422 (a : Fin 4) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 4) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 4, (∑ j, yn 377 j * nWordCached1445 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX377Result4to81422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x377_physical4to81422 (a : Fin 4) :
    ∀ k, (∑ j, (y 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX377Result4to81422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX377Result4to81422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_x377_physical4to81422
end RectangularH3.Case3aD8Gale
