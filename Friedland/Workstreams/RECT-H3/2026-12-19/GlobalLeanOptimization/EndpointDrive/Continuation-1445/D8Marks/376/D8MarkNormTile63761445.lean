import D8MarkNormWords3761445
namespace RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile6
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨42+j.val, by omega⟩
private def qds : Array Nat := #[0x2b7f2f6e36082eb42aa637792f9a30b72cd4391b32d4305139453823341d315e344f2b6d32aa2f3a35ca32023442330f38b135f4302131072bfc2ccd2fd0340134b4347034e82c522d9b3a64398032dd34f32f8a34293d7a33712b2e370a2e6b32b834a332af364833d22d9a2f8e2eaf2d4b,0x27b52cce318c2c9c29dc31c62c742db72b2e35352bbc30a732c731fb2d452f0931e0268c2af82fe333be2c0c2d9b326134e628192c382c862a6f2bf22e592e5731962fb72fb22c912936333b322b30e02c782a8c2ffe37de33f6281a3577268f2ebe2c022f64313831262fef26bf2b1e2d09,0x27d030d0371c31cb2f3433f42a782eeb2df3347437d935af339c398f3451304b34742ef2331a30dd32b52d9c33ea346736a934fd30122e892c532f1c30903249351d323635ad30852ba437b9325c2dc734412b2d355836bb3095297f33ac28ec2fe232fa2c5e377c2ee734522bfa2ea82a9f,0x297d2ffe393134c2345236aa332d2f262f64381f32e733dd3592351731c035df388f32142fec35de368b2f2d352b324239de35ef30d830432e842f3735fd37f037b5365436572ee029fa35d53841382c35243165374f3a0b359a2e4f36592e5c33b030282e4935a6335333d9299430b62ee2,0x246228422fc42b01293934af26e22d812c8a32bc2fb92ec736202e04330b2d8532f527e02f31327a2d9f26182a27321b344f2f952dec2a86270a2c162ef52caa31002da42ee42e292904329a2d4a2da32f6c2d2b329836fc32d1268f2ea526d62ac82f14267c33c42b26309627632dcb2963,0x29d52d66358a33c7339934c62b012f3e3328378c35f233d734ac347e373c3469368027a830a134ee32df34df32e335893c293475317a34c33232305333ef3351351431a9363c32a42f9e3a5631d235333685313d33fc3de433f82daf37142fac3675323e31df3a5835483371301533b332e6,0x26742e222cf927d026d12e6c243c28f12aa130882ced2f6130822ec62d842c1f2f96234e2d872ae12a272e9b2ba32ac8343629b324c22a98291629c32cd92ad52eef282d2f3f2aa1262331b72ba32ef82ec4293e2fff31352c7327fd2fe725602af128e5280830a12aed2d4f290d2927285c]
private def q (i : Fin 7) (j : J) := (qds[i.val]! >>> (16*j.val)) % 65536
private theorem checked : ∀ i : Fin 7, (∑ j : I, left (row i) j * word j) =
    pack beta (List.ofFn (res (row i))) + 1009*pack beta (List.ofFn (q i)) := by decide +kernel
theorem normalized (i : Fin 7) (k : J) :
    (∑ j : I, (left (row i) j : ZMod 1009) * mark376Physical1422 (markRow j) k) =
      (res (row i) k : ZMod 1009) := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => left (row i)) c (fun i => res (row i)) q word words_read
    (fun i => raw_fit (row i))
    (fun i => res_bound (row i))
    (by
      intro i j
      have hq : q i j < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) j
      change _ < 67108864
      omega)
    checked i k
  simpa only [c_physical] using e
#print axioms normalized
end RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile6
