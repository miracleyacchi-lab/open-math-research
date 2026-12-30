import CheckRows29
namespace RectangularH3.V24Central.DP29
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000
def scan (n:ℕ) (p:ℕ→Bool) : Bool := Nat.rec true (fun j ok=>Bool.and ok (p j)) n
def lane (a b c r k w i : ℕ) : Bool :=
  let j := (Nat.mod (Nat.sub (Nat.add i a) 1) a)
  let mi := (Nat.sub (Nat.div (Nat.mul (Nat.add i 1) r) a) (Nat.div (Nat.mul i r) a))
  let mj := (Nat.sub (Nat.div (Nat.mul (Nat.add j 1) r) a) (Nat.div (Nat.mul j r) a))
  let d := (Nat.sub (Nat.sub (Nat.div (Nat.mul (Nat.add i 2) r) a) (Nat.div (Nat.mul i r) a)) b)
  let e := (Nat.sub (Nat.add mj mi) b)
  let g := (Nat.add i k)
  let mg := (Nat.sub (Nat.div (Nat.mul (Nat.add g 1) r) a) (Nat.div (Nat.mul g r) a))
  let mp := (Nat.sub (Nat.div (Nat.mul g r) a) (Nat.div (Nat.mul (Nat.sub g 1) r) a))
  let mn := (Nat.sub (Nat.div (Nat.mul (Nat.add g 2) r) a) (Nat.div (Nat.mul (Nat.add g 1) r) a))
  let u := (Nat.mod (Nat.shiftRight w (Nat.mul 11 i)) 2048)
  let v := (Nat.mod (Nat.shiftRight w (Nat.mul 11 j)) 2048)
  let q := (Nat.div u d)
  let sr := (Nat.mod u d)
  let ss := (Nat.mod v e)
  let pi := (Nat.sub mi q)
  let qi := (Nat.div (Nat.sub (Nat.add u d) 1) d)
  let qj := (Nat.div (Nat.sub (Nat.add v e) 1) e)
  let pc := (Nat.sub mi qi)
  let pd := (Nat.sub mj qj)
  let ell := (Nat.sub c (Nat.add mg mp))
  let h := (Nat.sub b mg)
  let need := (Nat.add (Nat.add (Nat.sub (Nat.mul pi (Nat.add d 1)) sr) v) qj)
  let vol := (Nat.mul h ell)
  let cap := (Nat.sub (Nat.sub (Nat.sub (Nat.sub r mg) mp) pi) qj)
  let de := (Nat.sub vol need)
  (Bool.and (Nat.ble 2 d) (Bool.and (Nat.ble (Nat.succ d) h) (Bool.and (Nat.ble (Nat.succ d) (Nat.sub b mn)) (Bool.and (Nat.ble (Nat.add h 3) pc) (Bool.and (Bool.or (Nat.beq sr 0) (Nat.ble (Nat.sub (Nat.mul 2 d) sr) pc)) (Bool.and (Nat.ble (Nat.add mp mg) c) (Bool.and (Nat.ble (Nat.succ qj) ell) (Bool.and (Nat.ble (Nat.mul pi (Nat.add d 1)) (Nat.mul h (Nat.sub ell qj))) (Bool.and (Nat.ble need vol) (Bool.and (Bool.or (Bool.and (Nat.beq ss 0) (Nat.ble (Nat.mul (Nat.sub a 3) h) de)) (Bool.and (Bool.not (Nat.beq ss 0)) (Bool.and (Nat.ble (Nat.add (Nat.mul (Nat.sub a 4) h) pd) de) (Nat.ble (Nat.add pd (Nat.mul (Nat.sub h (Nat.sub pd (Nat.sub e ss))) ell)) de)))) (Nat.ble de cap)))))))))))
def fast (a b c k w : ℕ) : Bool :=
  let r:=(Nat.div (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul a b) c) a) b) c) 3) (Nat.sub (Nat.add (Nat.add a b) c) 2))
  Bool.and (Bool.and (Nat.ble 13 a) (Bool.and (Nat.ble 2 k) (Nat.ble k 4))) (scan a (lane a b c r k w))
def batchFast (n w : ℕ) : Bool :=
  scan n fun j=>
    let z:=Nat.shiftRight w (Nat.mul 291 j)
    fast (Nat.mod (Nat.shiftRight z 286) 32) (Nat.mod (Nat.shiftRight z 277) 512)
      (Nat.mod (Nat.shiftRight z 267) 1024) (Nat.mod (Nat.shiftRight z 264) 8) z
structure Paid where
  n : ℕ
  w : ℕ
  ok : batchFast n w = true
end RectangularH3.V24Central.DP29
