import Init
namespace H2Numbers
def inverseRows (n : Nat) (src : Array Nat) (spread : Nat → Nat) : Array Nat := Id.run do
  let mask := ((1 <<< (39*(2*n)))-1)/((1 <<< 39)-1)
  let reduce := fun (v : Nat) =>
    let q := ((v * (16777216 / 1009)) >>> 24) &&& (mask * 4095)
    let r := v - 1009*q
    r - 1009 * (((r + mask * (2048-1009)) >>> 11) &&& mask)
  let mut rows := (Array.range n).map fun i => spread (src[i]?.getD 0) + (1 <<< (39*(n+i)))
  for i in [:n] do
    let shift := 39*i
    let mut p := i
    for _ in [:n] do
      if p >= n || ((rows[p]?.getD 0 >>> shift) &&& 1023) != 0 then break
      p := p + 1
    if p >= n then return #[]
    let v := rows[p]?.getD 0
    let a := (v >>> shift) &&& 1023
    let mut b := 1
    for _ in [:1007] do b := (b*a)%1009
    let u := reduce (b*v)
    rows := rows.setIfInBounds p (rows[i]?.getD 0)
    rows := rows.setIfInBounds i u
    for j in [:n] do
      if i != j then
        let x := rows[j]?.getD 0
        let c := (x >>> shift) &&& 1023
        if c != 0 then rows := rows.setIfInBounds j (reduce (x+(1009-c)*u))
  return rows.map fun v => v >>> (39*n)
end H2Numbers
