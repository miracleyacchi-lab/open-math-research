import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 6) : Fin 37 := ⟨30+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x1f199b0bcb56b3040b664118cf05b81d39e07997236e9af79d6fae0dab12616795e230b7c8e026a2d425312e741cd07872bd92c713d28c488493d59a51a1cc12a3f8cd105fe2169,0x2e79f52b086c32c984cfd91f44209a13f91a932d60e3c7d4a17217ebd47af748c04dc124da9f3694002c290594209c3b66bba1d6a9d7c61e27c9cd0906dbb0a20312ebd1c134b00,0xa5c79ff461d97db6b6476911085aee5d07b2ed8162dee8ccd50950d6a59879cc1e6653e61ee23a79413d19aae9565cb08a80dd2a9b85463015ef68232a848d86655bd2dd8afa08,0x13d990069ca68c7fab2659ad5c429a6db506949220a6c438a03d4dd79eda0da1c1d6c9d119be643f6010ae319cc40040e545d7c09a4c9c613ba152ebf81ca14a8aaea6af09a4741,0x6729f12ebb65e8483f873a96cdf34eb0645a0d4664acd617e29ddcd9f4eaa75ba5094b36e67a245814a386758b133424d84c2dfb2831aa562f87f9078a6143533c842693d360a2,0x1af27d4903ea310bea70bd0e69d587965db692ab82383db97ef207790cbadc8c405c5397d4151360f432e9b056567b6688e9fbdf95a505ae0d0c2d456ce5da3cf9c5be442d830d1]
private def qw : Array Nat := #[0x95c08960ba3084d084f0d6f09410b6608a90a710e2e092606fe0af70cb10ab3093408ff08ba0c5808b308df09b70e1f07720b78088a08040c280c4b071f07e90aac09d90b4d0cf50bdd0b430e9108d30b790e660bc30c980b8a09af0c09094f0fe40a280ed6083e08450c9509f90a5c0f5d,0x4e40d3d0876078909a20b300c880e900ac00c040acd0f310b230d480cce0c690bb40c650e600b6c0a190b6e086007ae0cec0dc50c7d0c4a06fd0e070e4a0c200d61095d0d730a9f0c830db0087a0df40d160b110b920de0095f09a10e6f0b660b0e0b661093096f0d3b0e290a1a0b2b0ecd,0xcf507c10bc408310b5a07a509a70823082007e208700a8a07dd0a0f0aaa0a960be0078205350af20bf308f70bfa077507570b230a2b0d2109c009fe098a0f130a280bf8063b0d4209280b8c0a5f09ef07560a1b09730a350ce8079a074a0b510be60c9607380a5d096b0bba0b7109e209e8,0xaff0c450e730b7d0a000a7e0bc509a705c10a690ca10ace09590bd20a0e0ccb076a086d092d0c490aa30b24085d101f0ca5097a0c2c0c7808d008e40afe0ec40c5e0ffb0e260aa60c5c089a0b80075d0a5309150c070910094806040c7007e10ecd0c370e74097f0c080bb00a170b5a0a06,0xbe60d0008f40bf60d000a490ade0caf0e3e0cf90c330bfc0d200beb09110b250c460dc50d6f0b920a9e0bf10bbf0e8f0b4709f60e810a4d09330a780b510d32089d0c100a690a730bcc0a430c0b0972096a0c590a2d08da0bc20f35086208e60a700c150a070bbf0bbf0e7a0c960bb60a47,0xb9c0a8a09660d000b78074e0da30ebb0d270a710d8d0a2c0e420c380efe097e05920d960c2b0c7f0ae00da5092a0c360a290b030abc0df00bee098d097d0e2a0fb50da3088d0bda0d200e360d6210590a5b0a5f073609950c39098d0bc50c1308140a5f0abb0a1b098a0bbe0a3d0bb60b38]
def armY377Result30to361422 (a : Fin 6) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 6) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 6, (∑ i, xn 377 i * nWordCached1445 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY377Result30to361422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y377_physical30to361422 (a : Fin 6) :
    ∀ k, (∑ i, (x 377 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY377Result30to361422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY377Result30to361422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_y377_physical30to361422
end RectangularH3.Case3aD8Gale
