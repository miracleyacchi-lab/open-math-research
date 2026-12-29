import FC953
namespace FCCheck
set_option Elab.async false
set_option maxRecDepth 120000

def rk (a b x : Nat) := a*b-a*b*(a+b-2)/(x+(a+b-2))

def slack (a b x z : Nat) :=
  let l:=a+b-2
  (if x=z then rk a b z*(l+z)-a*b*z else l+z-1)/a+1

def initial (a b x z : Nat) :=
  decide (2*(rk a b z/a)-b<14 ∨ 13070<rk a b x ∨ 10*a≤b ∧ 2*(a+b-2)<x+6)

def center (a b x z w : Nat) :=
  let l:=a+b-2
  let U:=rk a b x
  let V:=rk a b z
  let m:=U/a
  let M:=V/a
  let d:=2*m-b
  let D:=2*M-b
  let A:=((a-1)*(2*b+(z-l)+a-4)+4*a)/a
  let g:=(A+(if w=0 then 0 else D-1))/d
  let t:=(M+1)+g+1+slack a b x z+b+(D+2)
  let v:=U-t
  decide (4≤d ∧
    (D+2<b-(M+1) ∨ 6*V+3*a<4*a*b) ∧ b+D+2≤x ∧
    g+4≤d ∧ 2*(D+2)+g≤m+w ∧ a*w<d ∧
    (a-3)*(b-m)+(D+2)≤v ∧
    M+1+(g+1)*(z-b-d)≤v ∧
    D+1+g*(b-m-d-1)+(b-m-1)≤v ∧ t≤U)

def free (a b x z : Nat) :=
  let U:=rk a b x
  let V:=rk a b z
  let m:=U/a
  let M:=V/a
  let q:=2*U/a-b
  let K:=2*V/a-b+1
  decide (1≤q ∧ 7*K+4≤m ∧ 3*K+1≤x-b ∧
    2*b+(z-(a+b-2))+a≤3*(m*q) ∧ V-b-q≤(b-(M+1))*(x-b-K) ∧
    4*(M+1)+(z-b-q-1)*K+slack a b x z≤U-b-K)

def splitC (a b x z : Nat) :=
  let m:=rk a b x/a
  let M:=rk a b z/a
  let d:=2*m-b
  let D:=2*M-b
  let t:=z-(a+b-2)
  decide (2≤d ∧ 120≤b ∧ 100*t≤43*b ∧ 3*(D+2)≤m ∧
    4*D*max (z-b-d) (D+2)+(M+2*(2*b+t+a)+2)≤2*d*m)

def direct (a b c : Nat) :=
  let r:=rk a b c
  let e:=a*b-r
  decide (e%a=0 ∨ e%b=0 ∨ min ((a-1)*(b-1)-1) (r*(a+b-2)/e)≠c)

def spot (a b c : Nat) :=
  let r:=rk a b c
  let l:=a+b-2
  let k:=r/c
  let m:=r%c
  let y:=a*b-r-l*k
  let h:=max 1 ((c*y+m-1)/m)
  let u:=max ((c-1)*h/(2*c)) (k+(m-1)*h/(2*c))+1
  let v:=min (2*k) (min (k+(2*m-c)*h/(2*c)) (2*m*h/(2*c)))
  decide (36≤c ∧ a≤b ∧ 5≤k ∧ 2*(k+1)≤a ∧ 3*(k+1)+3≤b ∧
    h≤c ∧ h≤l ∧ c*y≤m*h ∧ 2*u+10≤k*(k-1)+2*v)

def extra : List (Nat × Nat × Nat) := [(27, 183, 411), (27, 186, 417), (27, 186, 418), (27, 187, 420), (27, 189, 423), (27, 190, 427), (27, 191, 429), (27, 192, 429), (27, 192, 430), (27, 193, 432), (27, 193, 433), (27, 193, 434), (27, 194, 435), (27, 194, 436), (27, 195, 435), (27, 195, 436), (27, 195, 437), (27, 196, 438), (27, 196, 439), (27, 196, 440), (27, 197, 441), (27, 197, 442), (27, 198, 441), (27, 198, 442), (27, 198, 443), (27, 198, 444), (27, 199, 444), (27, 199, 445), (27, 199, 446), (27, 199, 447), (27, 201, 447), (27, 201, 448), (27, 201, 449), (27, 201, 450), (27, 201, 451), (27, 202, 261), (27, 202, 450), (27, 202, 451), (27, 202, 452), (27, 202, 453), (27, 204, 453), (27, 204, 454), (27, 204, 455), (27, 204, 456), (27, 204, 457), (27, 204, 459), (27, 205, 456), (27, 205, 457), (27, 205, 458), (27, 205, 459), (27, 205, 461), (27, 208, 462), (27, 208, 463), (27, 208, 464), (27, 208, 465), (27, 208, 467), (27, 208, 468), (27, 212, 471), (27, 212, 472), (27, 212, 473), (27, 212, 475), (27, 212, 476), (27, 212, 477), (28, 178, 239), (29, 182, 244), (30, 186, 249), (30, 212, 279), (31, 190, 254), (31, 194, 258), (31, 213, 279), (31, 216, 284), (32, 194, 259), (32, 198, 263), (33, 191, 260), (33, 198, 264), (33, 202, 268), (34, 178, 246), (34, 202, 269), (34, 204, 276), (35, 208, 281), (36, 166, 237), (36, 212, 286), (37, 192, 263), (37, 194, 270), (37, 213, 286), (37, 214, 289), (37, 216, 291), (38, 172, 245), (38, 213, 287), (39, 191, 267), (39, 198, 271), (39, 213, 288), (41, 202, 277), (41, 208, 288), (41, 225, 307)]

def lowerStep (a b x z k mask : Nat) : Bool :=
  if k=0 then initial a b x z else
  if k≤2 then center a b x z (if k=1 then 0 else (2*(rk a b x/a)-b-1)/a) else
  if k=3 then free a b x z else
  if k=4 then splitC a b x z else
  (decide (x=z) && (if k=5 then direct a b x else if k=6 then spot a b x
    else if k=7 then mask.testBit (x-(a+b-2)) else decide ((a,b,x)∈extra)))

def lower (a b t mask : Nat) : Nat → Nat → Nat → Bool
  | 0,x,_ => decide (t<x)
  | n+1,x,code =>
    let z:=code%1024
    let k:=(code >>> 10)%16
    lowerStep a b x z k mask && lower a b t mask n (z+1) (code >>> 14)

def batchL (a b : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | n+1,ts,ms,code =>
    let k:=code%128
    lower a (b+n) (ts%1024) (ms%2^512) k (a+(b+n)-2+28) (code >>> 7) &&
    batchL a b n (ts >>> 10) (ms >>> 512) (code >>> (7+14*k))
end FCCheck

