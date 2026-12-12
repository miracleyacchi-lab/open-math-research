import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits112 : ℕ := 1437992298814706443676607336947605440735791210409819623600863526536233644864675772268473100344557066612172769592947281148608784712572606473170713872291581510528141156091990147759085581320293515485258875242024395369774056808106432256769582278679597530333179441472859491041600430774429689951035996160346752567482244141829041912880641201698511038

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code112 : code (112 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 112 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits112/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod112 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 112 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  decide +kernel

private def fastDigits113 : ℕ := 291119480241609234939744229056713387326829264324955329610401246246395316809586490648713754134742676599205302506959186222200199724956599959303255379557213227698297696204699211481364683077010498508435302883147131253660949035885626927839195785666857277228529059860540119106048727075382252976192982341916872453173005946121160925226438549741770820

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code113 : code (113 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 113 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits113/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod113 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 113 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  decide +kernel

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
