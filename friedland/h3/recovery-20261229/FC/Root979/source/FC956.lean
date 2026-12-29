import FC954
namespace FCCheck
set_option Elab.async false
def batchU (a b : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,ts,code =>
    let k:=code%32
    upper a (b+n) (ts%1024) k (3*(b+n)+1) (code >>> 5) &&
    batchU a b n (ts >>> 10) (code >>> (5+20*k))
end FCCheck
