"""Generate two concrete ordered cross block Lean pilot certificates.
Pinned seed table, exact modular algebra. Lean must independently verify
all entries, left inverses, source factors, and kernel implication.
"""
from audit_cross_commutator import *
def literal(A):return "#["+",".join(map(str,np.asarray(A).ravel().tolist()))+"]"
def generate(row,b,c):
 a,m,q,h,k,n,r,seed=row
 data=draws(seed,2*k*h+n*a*(a+2*(h+2)))[2*k*h:].reshape(n,a,-1)[np.arange(q)%n]
 x=data[:,:,:a]*(1+draws(173,q*a).reshape(q,a)%1008)[:,None,:]%P
 y=data[:,:,a:a+2];z=data[:,:,a+h+2:a+h+4]
 Ab,s=slope_matrix(x[b],y[b],inverse(x[b]))
 Bc,t=slope_matrix(x[c],z[c],inverse(x[c]))
 P0=y[b,:,0,None]*x[b]%P;P1=y[b,:,1,None]*x[b]%P
 Q0=z[c,:,0,None]*x[c]%P;Q1=z[c,:,1,None]*x[c]%P
 L=inverse((P0+s*P1)%P);M=inverse((Q0+t*Q1)%P)
 C=(Ab@Bc-Bc@Ab)%P;N=inverse(C)
 assert N is not None and np.array_equal(L@P1%P,Ab) and np.array_equal(M@Q1%P,Bc)
 out=f"""
namespace Pilot{a}_{m}_{b}_{c}
abbrev I := Fin {a}
abbrev F := ZMod 1009
def mat (A : Array ℕ) : Matrix I I F := fun i j => (A[i.val*{a}+j.val]?.getD 0 : F)
def vec (A : Array ℕ) : I → F := fun i => (A[i.val]?.getD 0 : F)
def Xb := mat {literal(x[b])}
def Xc := mat {literal(x[c])}
def y0 := vec {literal(y[b,:,0])}
def y1 := vec {literal(y[b,:,1])}
def z0 := vec {literal(z[c,:,0])}
def z1 := vec {literal(z[c,:,1])}
def P0 : Matrix I I F := fun i j => y0 i * Xb i j
def P1 : Matrix I I F := fun i j => y1 i * Xb i j
def Q0 : Matrix I I F := fun i j => z0 i * Xc i j
def Q1 : Matrix I I F := fun i j => z1 i * Xc i j
def L := mat {literal(L)}
def M := mat {literal(M)}
def A := mat {literal(Ab)}
def B := mat {literal(Bc)}
def N := mat {literal(N)}
def s : F := {s}
def t : F := {t}
def base (b j : ℕ) := 2*{k}*{h}+((b%{n})*{a}+j)*({a}+2*({h}+2))
def sourceX (b : ℕ) (i j : I) : F :=
  (((1+draw 173 (b*{a}+j.val)%1008)*draw {seed} (base b i.val+j.val) : ℕ) : F)
def sourceY (b d : ℕ) (i : I) : F := (draw {seed} (base b i.val+{a}+d) : F)
def sourceZ (b d : ℕ) (i : I) : F := (draw {seed} (base b i.val+{a}+({h}+2)+d) : F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem source_exact : (∀ i j, Xb i j=sourceX {b} i j ∧ Xc i j=sourceX {c} i j) ∧
    (∀ i, y0 i=sourceY {b} 0 i ∧ y1 i=sourceY {b} 1 i ∧
          z0 i=sourceZ {c} 0 i ∧ z1 i=sourceZ {c} 1 i) := by
  have hx : ∀ i j : Fin {a}, (Xb i j).val=(sourceX {b} i j).val ∧
      (Xc i j).val=(sourceX {c} i j).val := by decide +kernel
  have hy : ∀ i : Fin {a}, (y0 i).val=(sourceY {b} 0 i).val ∧
      (y1 i).val=(sourceY {b} 1 i).val ∧
      (z0 i).val=(sourceZ {c} 0 i).val ∧ (z1 i).val=(sourceZ {c} 1 i).val := by decide +kernel
  exact ⟨fun i j => ⟨val_eq (hx i j).1,val_eq (hx i j).2⟩,
    fun i => ⟨val_eq (hy i).1,val_eq (hy i).2.1,val_eq (hy i).2.2.1,val_eq (hy i).2.2.2⟩⟩

"""
 for name,e in [('leftL','L*(P0+s • P1) = (1 : Matrix I I F)'),('leftM','M*(Q0+t • Q1) = (1 : Matrix I I F)'),('normA','L*P1=A'),('normB','M*Q1=B'),('leftN','N*(A*B-B*A) = (1 : Matrix I I F)')]:
  lhs,rhs=e.split('=',1)
  out+=f"""
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem {name} : {e} := by
  have h : ∀ i j : Fin {a}, (({lhs.strip()}) i j).val = (({rhs.strip()}) i j).val := by decide +kernel
  ext i j
  exact val_eq (h i j)
"""
 out+=f"""
theorem pilot_kernel (f00 f01 f10 f11 : I → F)
    (hb0 : (fun i => sourceY {b} 0 i * ∑ j, sourceX {b} i j * f00 j +
      sourceY {b} 1 i * ∑ j, sourceX {b} i j * f10 j) = 0)
    (hb1 : (fun i => sourceY {b} 0 i * ∑ j, sourceX {b} i j * f01 j +
      sourceY {b} 1 i * ∑ j, sourceX {b} i j * f11 j) = 0)
    (hc0 : (fun i => sourceZ {c} 0 i * ∑ j, sourceX {c} i j * f00 j +
      sourceZ {c} 1 i * ∑ j, sourceX {c} i j * f01 j) = 0)
    (hc1 : (fun i => sourceZ {c} 0 i * ∑ j, sourceX {c} i j * f10 j +
      sourceZ {c} 1 i * ∑ j, sourceX {c} i j * f11 j) = 0) :
    f00=0 ∧ f01=0 ∧ f10=0 ∧ f11=0 := by
  obtain ⟨hx,hy⟩ := source_exact
  have hb (u v : I → F)
      (hh : (fun i => sourceY {b} 0 i * ∑ j, sourceX {b} i j * u j +
        sourceY {b} 1 i * ∑ j, sourceX {b} i j * v j)=0) :
      P0.mulVec u+P1.mulVec v=0 := by
    funext i
    have hi := congrFun hh i
    simpa only [Pi.add_apply,Pi.zero_apply,P0,P1,Matrix.mulVec,dotProduct,
      (hy i).1,(hy i).2.1,fun i j => (hx i j).1,Finset.mul_sum,mul_assoc] using hi
  have hc (u v : I → F)
      (hh : (fun i => sourceZ {c} 0 i * ∑ j, sourceX {c} i j * u j +
        sourceZ {c} 1 i * ∑ j, sourceX {c} i j * v j)=0) :
      Q0.mulVec u+Q1.mulVec v=0 := by
    funext i
    have hi := congrFun hh i
    simpa only [Pi.add_apply,Pi.zero_apply,Q0,Q1,Matrix.mulVec,dotProduct,
      (hy i).2.2.1,(hy i).2.2.2,fun i j => (hx i j).2,Finset.mul_sum,mul_assoc] using hi
  apply matrix_cross_kernel P0 P1 Q0 Q1 L M s t leftL leftM _
    f00 f01 f10 f11 (hb _ _ hb0) (hb _ _ hb1) (hc _ _ hc0) (hc _ _ hc1)
  intro v hv
  rw [normA,normB] at hv
  exact kernel_of_left_inverse _ N leftN v hv
end Pilot{a}_{m}_{b}_{c}
"""
 return out,dict(a=a,m=m,b=b,c=c,s=s,t=t)
def main():
 raw=Path(sys.argv[1]).read_bytes()
 assert hashlib.sha256(raw).hexdigest()=="978b9f73676c178409225be2e65e4e3cd1f509a383c8949505314ac22890d9b0"
 rows=[tuple(map(int,r)) for r in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩",raw.decode().split("def table : Array Format := #[",1)[1].split("]\n",1)[0])]
 out="""import CrossCommutator
open scoped BigOperators
open Matrix
namespace ResearchVerification.Friedland.Submission.CrossCommutator
def lcg (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | i+1 => (1664525*lcg seed i + 1013904223) % (2^32)
def draw (seed i : ℕ) : ℕ := ((lcg seed (i+1))/256)%1009
local instance prime1009 : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem val_eq {x y : ZMod 1009} (h : x.val=y.val) : x=y := by
  calc
    x = (x.val : ZMod 1009) := (ZMod.natCast_zmod_val x).symm
    _ = (y.val : ZMod 1009) := congrArg (fun n : ℕ => (n : ZMod 1009)) h
    _ = y := ZMod.natCast_zmod_val y
"""
 meta=[]
 for a,m,b,c in [(8,33,0,1),(9,70,0,2)]:
  x,info=generate(next(r for r in rows if r[:2]==(a,m)),b,c)
  out+=x;meta.append(info)
 out+="\nend ResearchVerification.Friedland.Submission.CrossCommutator\n"
 Path(sys.argv[2]).write_text(out)
 print(meta)
if __name__=="__main__":main()
