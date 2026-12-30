import FA1335PhysicalRateChunk02039
import FA1335PhysicalRateChunk12039
import FA1335PhysicalRateChunk22039
namespace RectangularH3.FAActual13352039
theorem allRates (p : Fin ntr) : allReducedRateChecks p := by
  have hp:p.val<258 := p.isLt
  by_cases h0 : p.val<16
  · let x : Fin 16 := ⟨p.val-0,by omega⟩
    have he : rateLift0 x=p := by apply Fin.ext; change 0+(p.val-0)=p.val;omega
    rw [←he]
    exact rateChunk0 x
  · by_cases h16 : p.val<32
    · let x : Fin 16 := ⟨p.val-16,by omega⟩
      have he : rateLift16 x=p := by apply Fin.ext; change 16+(p.val-16)=p.val;omega
      rw [←he]
      exact rateChunk16 x
    · by_cases h32 : p.val<48
      · let x : Fin 16 := ⟨p.val-32,by omega⟩
        have he : rateLift32 x=p := by apply Fin.ext; change 32+(p.val-32)=p.val;omega
        rw [←he]
        exact rateChunk32 x
      · by_cases h48 : p.val<64
        · let x : Fin 16 := ⟨p.val-48,by omega⟩
          have he : rateLift48 x=p := by apply Fin.ext; change 48+(p.val-48)=p.val;omega
          rw [←he]
          exact rateChunk48 x
        · by_cases h64 : p.val<80
          · let x : Fin 16 := ⟨p.val-64,by omega⟩
            have he : rateLift64 x=p := by apply Fin.ext; change 64+(p.val-64)=p.val;omega
            rw [←he]
            exact rateChunk64 x
          · by_cases h80 : p.val<96
            · let x : Fin 16 := ⟨p.val-80,by omega⟩
              have he : rateLift80 x=p := by apply Fin.ext; change 80+(p.val-80)=p.val;omega
              rw [←he]
              exact rateChunk80 x
            · by_cases h96 : p.val<112
              · let x : Fin 16 := ⟨p.val-96,by omega⟩
                have he : rateLift96 x=p := by apply Fin.ext; change 96+(p.val-96)=p.val;omega
                rw [←he]
                exact rateChunk96 x
              · by_cases h112 : p.val<128
                · let x : Fin 16 := ⟨p.val-112,by omega⟩
                  have he : rateLift112 x=p := by apply Fin.ext; change 112+(p.val-112)=p.val;omega
                  rw [←he]
                  exact rateChunk112 x
                · by_cases h128 : p.val<144
                  · let x : Fin 16 := ⟨p.val-128,by omega⟩
                    have he : rateLift128 x=p := by apply Fin.ext; change 128+(p.val-128)=p.val;omega
                    rw [←he]
                    exact rateChunk128 x
                  · by_cases h144 : p.val<160
                    · let x : Fin 16 := ⟨p.val-144,by omega⟩
                      have he : rateLift144 x=p := by apply Fin.ext; change 144+(p.val-144)=p.val;omega
                      rw [←he]
                      exact rateChunk144 x
                    · by_cases h160 : p.val<176
                      · let x : Fin 16 := ⟨p.val-160,by omega⟩
                        have he : rateLift160 x=p := by apply Fin.ext; change 160+(p.val-160)=p.val;omega
                        rw [←he]
                        exact rateChunk160 x
                      · by_cases h176 : p.val<192
                        · let x : Fin 16 := ⟨p.val-176,by omega⟩
                          have he : rateLift176 x=p := by apply Fin.ext; change 176+(p.val-176)=p.val;omega
                          rw [←he]
                          exact rateChunk176 x
                        · by_cases h192 : p.val<208
                          · let x : Fin 16 := ⟨p.val-192,by omega⟩
                            have he : rateLift192 x=p := by apply Fin.ext; change 192+(p.val-192)=p.val;omega
                            rw [←he]
                            exact rateChunk192 x
                          · by_cases h208 : p.val<224
                            · let x : Fin 16 := ⟨p.val-208,by omega⟩
                              have he : rateLift208 x=p := by apply Fin.ext; change 208+(p.val-208)=p.val;omega
                              rw [←he]
                              exact rateChunk208 x
                            · by_cases h224 : p.val<240
                              · let x : Fin 16 := ⟨p.val-224,by omega⟩
                                have he : rateLift224 x=p := by apply Fin.ext; change 224+(p.val-224)=p.val;omega
                                rw [←he]
                                exact rateChunk224 x
                              · by_cases h240 : p.val<256
                                · let x : Fin 16 := ⟨p.val-240,by omega⟩
                                  have he : rateLift240 x=p := by apply Fin.ext; change 240+(p.val-240)=p.val;omega
                                  rw [←he]
                                  exact rateChunk240 x
                                · let x : Fin 2 := ⟨p.val-256,by omega⟩
                                  have he : rateLift256 x=p := by apply Fin.ext; change 256+(p.val-256)=p.val;omega
                                  rw [←he]
                                  exact rateChunk256 x
theorem sourceOrder (p : Fin ntr) : orderOK p (source p) := (allRates p).1.1
theorem complementOrder (p : Fin ntr) : ∀i:Fin b,src p i=true→ orderOK p (basis p i) := fun i h=>((allRates p).2 i h).1
theorem sourceCode (p : Fin ntr) : ∀i:Fin a,leadCode p (source p) i=expectedCode p (source p) i := localRateCode p (source p) (allRates p).1
theorem complementCode (p : Fin ntr) : ∀z:Fin b,src p z=true→∀i:Fin a,leadCode p (basis p z) i=expectedCode p (basis p z) i := fun z h=>localRateCode p (basis p z) ((allRates p).2 z h)
#print axioms allRates
#print axioms sourceOrder
#print axioms complementOrder
#print axioms sourceCode
#print axioms complementCode
end RectangularH3.FAActual13352039
