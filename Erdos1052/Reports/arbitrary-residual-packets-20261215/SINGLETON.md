# Unconditional gcd surcharge at every five-source singleton
2026-12-15 JST. Immediate but useful all-vertex consequence of PROOF.md. This theorem does not assume a low residual, high cross depth, a bounded number of roots, or a bounded path deficit.

Use any actual five-source quotient forest Q=(5^N+1)/(5^n+1) with n,N=4 mod8 and N/n odd>=3, and D its smooth mass. At every vertex v define d_v=sum w over root-to-v inclusive, kappa_v=n ceil(d_v/n), and
   gamma_v = gcd(N,kappa_v)-n if d_v>0,
             0 if d_v=0.
By the inherited lattice ceiling, kappa_v<N for the singleton all-minus mark at v. The surcharge is nonnegative. If d_v>0 and g=gcd(N,kappa_v)>n, then M=N/g>=3 odd. For this singleton R=1 and U<0; the prior five residual lattice excludes k=0 since U==1 mod4 whereas a negative centered representative -5^j==3 mod4. Thus the coverage bound in PROOF.md (7) would require at least tau(M)>=2 roots if V<=5^g-1. This is impossible. It follows that
   5^d_v (D_v/2) < A D/(5^g-1-5^j).
For g>=n+1 and j<n,
   A/(5^g-1-5^j) < (5/4) 5^(n-g):
equivalently (5^n-4)5^g >5^(n+1)(1+5^j), which follows from 5^g>=5^(n+1), 5^n-4>1+5^(n-1) (n>=4). For gamma_v=0 (including d_v=0) the prior all-singleton negative-shadow bound 5^d_v D_v<2D already applies. Hence uniformly, on EVERY vertex, 
   5^(d_v+gamma_v) D_v < (5/2)D.                     (S)
In particular w_v+gamma_v, not merely w_v, obeys the local budget
   w_v+gamma_v < log_5(5/2)
      + sum_(u outside T_v and not strict ancestor of v) w_u
      + log_5 2 sum_(u outside T_v) h_u.              (T)
This is an unconditional arithmetic surcharge on the cumulative path charge. For gamma_v=0 use the stronger earlier 2 or 2/3 constant where useful. If d_v>0 and a divisor J>n of N divides n ceil(d_v/n), then gamma_v>=J-n, so (T) forces an additional at least J-n off-path budget units even on an uncharged row.

Path integration: for any actual root-to-vertex path v_1,...,v_L in full remaining five forest n=4,N=e,H=Y-6,W=e-X-1, let K=sum w off path. Sum (T) over the path; outside subtree height <=H-L+i-1 at v_i, outside comparable chain charge <=K. Then
   W + sum_(i=1..L) gamma_(v_i)
   < (L+1)K + L log_5(5/2)
      + [L(H-L)+L(L-1)/2] log_5 2.                  (P)
For any divisor J>4 of e, let c_J count path vertices with d_v>0 and J|4 ceil(d_v/4). Then sum gamma >= c_J (J-4). This is stronger than the earlier charge concentration bound whenever the cumulative path charge hits a large shared divisor. Zero-charge runs at such a depth pay this inserted charge at every row, independently of their own w. No claim all paths must hit large divisors; in particular prime odd indices may have gamma_v=0 at all positive depths. Even (S),(P) do not give unrestricted absolute X bound. This is not Lean checked.
