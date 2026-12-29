import Init
namespace FCCheck
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 165000
def lane : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
fun a b c r k w i =>
  have j := ((i.add a).sub 1).mod a;
  have mi := (((i.add 1).mul r).div a).sub ((i.mul r).div a);
  have mj := (((j.add 1).mul r).div a).sub ((j.mul r).div a);
  have d := ((((i.add 2).mul r).div a).sub ((i.mul r).div a)).sub b;
  have e := (mj.add mi).sub b;
  have g := i.add k;
  have mg := (((g.add 1).mul r).div a).sub ((g.mul r).div a);
  have mp := ((g.mul r).div a).sub (((g.sub 1).mul r).div a);
  have mn := (((g.add 2).mul r).div a).sub (((g.add 1).mul r).div a);
  have u := (w.shiftRight (Nat.mul 11 i)).mod 2048;
  have v := (w.shiftRight (Nat.mul 11 j)).mod 2048;
  have q := u.div d;
  have sr := u.mod d;
  have ss := v.mod e;
  have pi := mi.sub q;
  have qi := ((u.add d).sub 1).div d;
  have qj := ((v.add e).sub 1).div e;
  have pc := mi.sub qi;
  have pd := mj.sub qj;
  have ell := c.sub (mg.add mp);
  have h := b.sub mg;
  have need := (((pi.mul (d.add 1)).sub sr).add v).add qj;
  have vol := h.mul ell;
  have cap := (((r.sub mg).sub mp).sub pi).sub qj;
  have de := vol.sub need;
  Nat.ble 2 d &&
    (d.succ.ble h &&
      (d.succ.ble (b.sub mn) &&
        ((h.add 3).ble pc &&
          ((sr.beq 0 || ((Nat.mul 2 d).sub sr).ble pc) &&
            ((mp.add mg).ble c &&
              (qj.succ.ble ell &&
                ((pi.mul (d.add 1)).ble (h.mul (ell.sub qj)) &&
                  (need.ble vol &&
                    ((ss.beq 0 && ((a.sub 3).mul h).ble de ||
                        !ss.beq 0 &&
                          ((((a.sub 4).mul h).add pd).ble de &&
                            (pd.add ((h.sub (pd.sub (e.sub ss))).mul ell)).ble de)) &&
                      de.ble cap)))))))))
def scan (n : Nat) (p : Nat → Bool) : Bool := Nat.rec true (fun j ok => ok && p j) n
def good (a b c r k w : Nat) := scan a (lane a b c r k w)

def rank (a b c : Nat) := (a*b*c+a+b+c-3)/(a+b+c-2)
def single (a b i v : Nat) :=
  let c := a+b-2+i
  let k := v%64
  Nat.ble 7 a && (Nat.ble 2 k && Nat.ble (k+3) a &&
    !(Nat.beq (2*k+2) a) && !(Nat.beq (2*k+1) a) && !(Nat.beq (2*k) a) &&
    good a b c (rank a b c) k ((v >>> 6)% 2^517))

def checkDP (a b : Nat) : Nat → Nat → Nat → Bool
  | 0, mask, _ => mask.beq 0
  | n+1, mask, data =>
    let i:=data%512
    single a b i (data >>> 9) &&
    checkDP a b n (mask ^^^ (1 <<< i)) (data >>> 532)

def series (a b : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, masks, data =>
    let k:=data%512
    checkDP a (b+n) k (masks%2^512) (data >>> 9) &&
    series a b n (masks >>> 512) (data >>> (9+532*k))

end FCCheck
