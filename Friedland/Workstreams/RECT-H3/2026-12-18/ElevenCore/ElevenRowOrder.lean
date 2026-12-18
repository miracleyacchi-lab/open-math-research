import ElevenLiteralMatrix

namespace RectangularH3.ElevenCore

def rowOrder (n h m k : ℕ) : List (Row n h m k) :=
  ((List.finRange (8*n-h)).flatMap fun s =>
    (List.finRange (8*m-k)).map fun q => Sum.inl (s,q)) ++
  ((List.finRange (8*n-h)).flatMap fun s =>
    (List.finRange m).map fun w => Sum.inr (Sum.inl (s,w))) ++
  ((List.finRange (8*n-h)).flatMap fun s =>
    (List.finRange 8).map fun i => Sum.inr (Sum.inr (Sum.inl (s,i)))) ++
  ((List.finRange n).flatMap fun w =>
    ((List.finRange 6).flatMap fun i =>
      (List.finRange m).map fun z =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (w,i,z))))) ++
    ((List.finRange 2).flatMap fun i =>
      (List.finRange 8).flatMap fun q =>
        (List.finRange m).map fun z =>
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (w,i,q,z))))))

end RectangularH3.ElevenCore
