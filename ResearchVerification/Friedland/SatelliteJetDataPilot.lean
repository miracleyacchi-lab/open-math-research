import ResearchVerification.Friedland.SatelliteJetTemplates

namespace ResearchVerification.Friedland.SatelliteJetTemplates

/-! Original jet(3,1,0,joint), GF(101),
seed 20264208, original retry 0. The dep coefficients are
exact integer dependences of the literal 21 local columns. -/
namespace Tile3
private def d : Data 3 3 1 0 0 3 := {
  x := #[36,60,10,50,71,64,20,100,34,13,56,58,42,25,7,35,65,31]
  y := #[1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,88,67,0,0,0,56,40,0,0,0,3,19]
  z := #[1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,43,19,0,0,0,59,99,0,0,0,27,55]
  dy := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,87,8,49,0,0,85,16,29,0,0,67,80,15,0,0]
  dz := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,87,26,0,0,18,83,77,0,0,72,59,46,0,0]
  py := #[37,66,56,6,64,77,73,88,67,1,77,2,22,96,93]
  pz := #[61,31,19,15,21,33,44,27,10,30,68,57,79,55,12]
  dep := #[30660393483720,62141707029600,55887324459120,292079347560,0,-28927732700160,0,-16303993336911,-22885415574260,-17965798999106,8422672026528,0,-22139024485760,0,24433619817600,11023782416640,0,0,0,0,0,-60412215160440,-192714911928000,-191416055664240,-1043140527000,0,103313331072000,0,24993786319017,61951031031400,58624440968482,-8132235060096,0,21375609848320,0,-21120233420160,0,11023782416640,0,0,0,0,78588195209463333680,-1574251269662401605000,-1849514650667715148920,-10643001643360028800,0,1054089956165891276800,0,-140453714401580393474,506066127848544758375,594553573308081157721,235442134274080037112,0,-618860518284021963040,0,436510944046518214720,0,0,-208357375803247462400,0,4062225849725738240,0] }
private def cols : Array (Fin 90) := #[0,1,2,4,5,6,7,9,10,11,12,13,14,15,16,18,19,20,21,23,24,25,26,27,28,29,30,32,33,34,35,37,38,39,40,41,42,43,44,45,47,48,49,50,52,53,54,55,56,57,58,60,61,62,63,65,68,69,70,71,73,74,75,87,88,89,78,79,80,81,82,83,84,85,86]
private def sel (i : Fin 75) : Aug 3 3 1 0 0 3 :=
  (augCode 3 3 1 0 0 3).symm (cols[i.val]?.getD 0)
private def swaps : Array (Fin 75) := #[0,25,50,5,10,15,20,25,27,15,10,20,31,56,26,20,16,21,30,25,27,27,31,37,62,50,32,27,31,35,36,38,32,36,43,68,38,38,39,39,40,41,42,44,48,49,69,53,48,56,50,56,66,53,62,73,62,58,63,74,65,69,67,64,68,71,66,67,68,69,70,71,72,73,74]
private def trace : List (Fin 75 × Fin 75) :=
  (List.finRange 75).map (fun i => (i,swaps[i.val]?.getD i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem supports : Respects d := by
  unfold Respects markAllowed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stages : StagesOK sel 63 0 := by
  unfold StagesOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rankCheck :
    CompactModularElimination.check (CompactModularElimination.ofMatrix (minor d sel)) trace=true := by
  decide +kernel

theorem verified : ∃ d : Data 3 3 1 0 0 3, ∃ sel : Fin 75 → Aug 3 3 1 0 0 3,
    Verified d sel 63 0 :=
  ⟨d,sel,checked d sel 63 0 trace supports stages depZero rankCheck⟩

#print axioms verified
end Tile3

end ResearchVerification.Friedland.SatelliteJetTemplates
