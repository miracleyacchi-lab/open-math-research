import CenteredHallFixedPilot
namespace RectangularH3.Centered

-- The transport input is the previously proved fixed Hall roster.
-- Each packet has a literal local length and one/two target offsets.
structure PilotGroup where
  len : ℕ
  toA : ℕ
  toB : ℕ
  sentA : ℕ
  sentB : ℕ
  mask : ℕ

def concreteGroups : ℕ → List PilotGroup
  | 0 => [⟨2,1,1,2,0,0⟩, ⟨2,2,2,2,0,0⟩, ⟨3,2,2,3,0,0⟩, ⟨3,2,2,3,0,0⟩, ⟨3,2,2,3,0,0⟩]
  | 1 => [⟨4,1,1,8,0,0⟩, ⟨4,1,1,8,0,0⟩, ⟨5,1,1,10,0,0⟩]
  | 2 => [⟨3,2,2,6,0,0⟩, ⟨5,1,2,2,8,2⟩, ⟨6,0,2,4,8,3⟩]
  | 3 => [⟨2,1,1,2,0,0⟩, ⟨2,1,1,2,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,2,2,3,0,0⟩, ⟨3,1,2,1,2,1⟩]
  | 4 => [⟨4,1,1,8,0,0⟩, ⟨4,1,1,8,0,0⟩, ⟨5,1,1,10,0,0⟩]
  | 5 => [⟨3,0,0,6,0,0⟩, ⟨5,1,2,2,8,2⟩, ⟨6,0,2,4,8,3⟩]
  | 6 => [⟨2,1,1,2,0,0⟩, ⟨2,1,1,2,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,1,1,3,0,0⟩]
  | 7 => [⟨4,1,1,8,0,0⟩, ⟨4,1,1,8,0,0⟩, ⟨5,0,1,1,9,1⟩]
  | 8 => [⟨3,2,2,6,0,0⟩, ⟨5,0,1,8,2,13⟩, ⟨6,0,2,8,4,10⟩]
  | 9 => [⟨2,1,1,2,0,0⟩, ⟨2,1,1,2,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,1,1,3,0,0⟩]
  | 10 => [⟨4,0,0,8,0,0⟩, ⟨4,2,2,8,0,0⟩, ⟨5,1,2,2,8,2⟩]
  | 11 => [⟨3,1,1,6,0,0⟩, ⟨3,1,1,6,0,0⟩, ⟨4,2,2,8,0,0⟩, ⟨4,1,2,2,6,2⟩]
  | 12 => [⟨4,1,1,8,0,0⟩, ⟨4,1,1,8,0,0⟩, ⟨5,1,1,10,0,0⟩]
  | 13 => [⟨3,2,2,6,0,0⟩, ⟨3,2,2,6,0,0⟩, ⟨4,0,2,1,7,1⟩, ⟨4,1,2,2,6,2⟩]
  | 14 => [⟨2,1,1,2,0,0⟩, ⟨2,1,1,2,0,0⟩, ⟨3,2,2,3,0,0⟩, ⟨3,2,2,3,0,0⟩, ⟨3,1,2,1,2,1⟩]
  | 15 => [⟨4,1,1,8,0,0⟩, ⟨4,1,1,8,0,0⟩, ⟨5,1,1,10,0,0⟩]
  | 16 => [⟨3,0,0,6,0,0⟩, ⟨3,2,2,6,0,0⟩, ⟨4,0,2,1,7,1⟩, ⟨4,1,2,2,6,2⟩]
  | 17 => [⟨2,1,1,2,0,0⟩, ⟨2,1,1,2,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,1,2,1,2,1⟩]
  | 18 => [⟨4,1,1,8,0,0⟩, ⟨4,1,1,8,0,0⟩, ⟨5,1,1,10,0,0⟩]
  | 19 => [⟨3,0,0,6,0,0⟩, ⟨3,0,0,6,0,0⟩, ⟨4,0,2,1,7,1⟩, ⟨4,1,2,2,6,2⟩]
  | 20 => [⟨2,1,1,2,0,0⟩, ⟨2,1,1,2,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,1,1,3,0,0⟩, ⟨3,1,1,3,0,0⟩]
  | 21 => [⟨4,2,2,8,0,0⟩, ⟨4,1,2,3,5,3⟩, ⟨5,0,2,4,6,5⟩]
  | 22 => [⟨3,1,1,6,0,0⟩, ⟨3,2,2,6,0,0⟩, ⟨4,2,2,8,0,0⟩, ⟨4,1,2,5,3,4⟩]
  | 23 => [⟨4,1,1,8,0,0⟩, ⟨4,1,1,8,0,0⟩, ⟨5,1,2,8,2,13⟩]
  | 24 => [⟨3,2,2,6,0,0⟩, ⟨3,2,2,6,0,0⟩, ⟨4,2,2,8,0,0⟩, ⟨4,2,2,8,0,0⟩]
  | _ => []

def pilotTokens (d p : ℕ) : List ℕ :=
  match d,p with
  | 1,3 => [1,2]
  | 1,4 => [1,3]
  | 2,4 => [1,2,5]
  | 2,5 => [1,2,3,4]
  | 2,6 => [1,3,3,5]
  | _,_ => []

def pilotMaskMass (d : ℕ) (G : PilotGroup) : ℕ :=
  (((pilotTokens d G.len).zipIdx).filterMap (fun (v,i) =>
    if G.mask.testBit i then some v else none)).sum

def pilotGroupAccepts (d : ℕ) (G : PilotGroup) : Bool :=
  decide (d+1≤G.len ∧ G.len≤2*d+2 ∧ G.toA<3 ∧ G.toB<3 ∧
    G.sentA+G.sentB=d*G.len ∧ (G.sentB=0 ∨
      (G.toA≠G.toB ∧ d+2≤G.len ∧ pilotMaskMass d G=G.sentA)))

def pilotGroupAt (G : PilotGroup) (t : ℕ) : ℕ :=
  (if G.toA=t then G.sentA else 0)+(if G.toB=t then G.sentB else 0)

def pilotLiteralMargin (j : Fin pilotA) (t : ℕ) : ℕ :=
  let s := hallLiteralSupply pilotPos pilotR pilotB
  let d := hallShiftedDemand pilotPos pilotR pilotB pilotC
  (finiteHallEdge pilotA pilotPos (rosterHallPrefix pilotPos s) (rosterHallPrefix pilotPos d)
    (rosterHallTotal pilotPos s) (-30) j t).toNat

def pilotDonorCheck (j : Fin pilotA) : Bool :=
  let d := hallOwnerDegree pilotPos pilotR pilotB j
  let gs := concreteGroups j.val
  decide ((gs.map PilotGroup.len).sum=FloorRoster.size pilotR j) &&
    gs.all (pilotGroupAccepts d) &&
    (List.range 3).all (fun t => decide ((gs.map (fun G => pilotGroupAt G t)).sum=pilotLiteralMargin j t))

def pilotReceiverSlack (g : Fin pilotA) : ℕ :=
  let e := hallReceiverHeight pilotPos pilotR pilotC g
  let K := hallOwnerWidth pilotR pilotB g
  let Z := hallLiteralDemand pilotPos pilotR pilotB pilotC g
  let incoming := (List.range 3).flatMap (fun (j : ℕ) =>
    let i := hallOwner pilotPos g (-(2+(j:ℤ)))
    ((concreteGroups i.val).filter (fun G => 0<pilotGroupAt G j)).map
      (fun G => (G.len,hallOwnerDegree pilotPos pilotR pilotB i)))
  let P := (incoming.map Prod.fst).sum
  let maxD := (incoming.map Prod.snd).foldl max 0
  K*e-(P+Z+(e-1)*maxD)

end RectangularH3.Centered
