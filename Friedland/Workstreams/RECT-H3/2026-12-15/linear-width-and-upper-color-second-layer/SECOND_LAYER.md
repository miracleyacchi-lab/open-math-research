# Full tangent rank across a fixed interval into the second layer

**M.** For each fixed \(0<\varepsilon<1/3\), there is a fixed \(\eta>0\), and \(a_0(\varepsilon)\), such that every strict H3 format with \(a\ge a_0(\varepsilon)\) and
\[
 b\le (4/3-\varepsilon)a^2,\qquad 2L\le E\le(2+\eta)L 
\]
has full critical tangent rank and the bounded integer-grid witness. This extends the prior first-layer bridge by a positive multiple of \(L\), not just finitely many offsets. The first-layer theorem is a separate pinned input. Fix \(\eta\) sufficiently small below; none of the arguments depends on prescribed Gale rank.

## 1. Literal projection and two-mark rank

Use the notation of the pinned exact radial proof: \(A=a-1,B=b-1,\beta=b/a^2,\tau=(E-L)/a^2,Q=E/L,\ N=ab,\ x=m/b\). If \(\beta\le1/500\), the floor relation \(E=\lfloor NL/(L+c)\rfloor\) gives \(ac/b^2>200\) uniformly for sufficiently large \(a\) and \(Q\le2.01\). Indeed \(c/(ab)>1/(Q+1/L)-L/(ab)\), with \(L/(ab)\le2/a\). Apply the pinned mixed-Hessian theorem \(ac\ge200b^2,\ E\ge2L\). Otherwise \(1/500\le\beta\le4/3-\varepsilon\). In this compact interval \(c\asymp ab\), \(p<c,\ H=E-p,\ r=(1-O(a^{-1}))ab,\ L=(1+O(a^{-1}))b\); exact movement gives \(u=H-m<C_w(Q-1)m,\ s=E-L-u+j,\ w\le L-m,\ C_w=c/(c-w)=1+O(a^{-1})\). Errors here are uniform on this compact interval. Take \(\eta<10^{-3}\).

For two labels \(i\ne j\), the *actual* intersection \(K_i\cap K_j\) has dimension \(h_*=E-2L+2\). It consists of forms on the \((a-2)\)-by-\((b-2)\) quotient with the other \(r-2\) generic projected pair radials prescribed to vanish. The radial conditions are independent up to the dimension of that quotient. On the kernel of \(G\mapsto G^t x_j\) for \(G\in P_i\), the map \(G\mapsto G y_j\) has kernel contained in \(K_i\cap K_j\) and image dimension at most \(a-2\). Hence a generic \(e_0=s-a+2-h_*\) plane evaluates injectively at every old first mark when \(e_0>0\), and
\[
 e_0\ge L-C_w(Q-1)m-a .
\]
Write \(n_2=\dim\pi_2J_i\). Select \(\lfloor a/500\rfloor\) independent second factors. Their full pure-first arms, modulo their own radial lines, remain independent after quotienting by the remaining radials because \(\lfloor a/500\rfloor(a-1)\le E\). This is the same literal quotient check as in the pinned square proof. Thus \(n_2\ge(1-O(a^{-1}))m\). The transpose frame incidence proof with these actual \(e_0\)-planes gives
\[
 (A-k)(n_2-k)\le d-e_0+n_2(B-n_2)/e_0 ,
\]
where \(d=E-L\) and \(k\) is the maximum rank of an actual \(G\in P_i\) on \(\pi_2J_i\). For \(e_0=\Omega(b)\) the right side is at most \(a+O(m)+\eta L\): the extra term \(h_*\le\eta L+2\) must not be discarded.

Set \(\Delta_*=E-2b\), \(q=\min(\lfloor(a-7)/2\rfloor,\lfloor\Delta_*/4\rfloor)\), and \(e'=\lceil qb/\Delta_*\rceil\). In the present region \(q\ge a/3\) for large \(a\), \(q\le e'\), and \(t=2e'+q\le3b/4+2\le\min(b,r)\). Also \(2q+7\le a,\ 0\le3b-E\), and the upper-pencil budget is \(tb\le e'E\). Thus with \(v=E/B\) and \(v'=2+q/e'\) the genuine upper pencil gives \(H\ge v'(m-n_1)\), \(n_1=\dim\pi_1J_i\). Its ceiling obeys
\[
 0\le v-v'\le E/(bB)+(\Delta_*/b)^2/q.
\]
Hence \((b/a)(v-v')/v=O(\eta^2)+O(a^{-1})\), since \(\Delta_*/b\le\eta+O(a^{-1})\). As in G62, use the *actual* \(C_w\), with \(C_w-1\le(w/L)(c/(c-L)-1)\), to bound normalized movement loss by \(\tau w/L+O(a^{-1})\). This and the radial lower estimate give
\[
 (b/a)n_1/m\ge 1-\tau(1-x)-O(\eta^2)-O(a^{-1}).
\]
The baseline before movement and rounding is \(1-O(a^{-1})\); \(\tau=(Q-1)\beta+O(a^{-1})\) here.

## 2. Exclude all contact sizes

If \(m<.2a\), use the exact radial correction and short selection (10) with \(t_s=\lfloor(u+1)p/s\rfloor+1<.45a\) for all large \(a\). Indeed \(p/s\le E/(d-u)<2.02\) and \(u<(1+\eta+O(a^{-1}))m\). The generic rank floor \(K\) there exceeds \(.98a\) from the matrix stratum inequality for \(r-t_s=(1-O(a^{-1}))N\); the left side of (10) is \(>(1.9+o(1))aN\) and the right \(<.9aN+o(aN)\). Thus the necessary \(t_s s\le(u+1)p\) is violated; no nonzero first-velocity assumption is used.

For \(.2a\le m\le.01b\), \(e_0=\Omega(b)\). Assuming \(k\le\lfloor\min(A,n_2)/2\rfloor\) makes the left of the transpose determinant bound at least \((.24+o(1))am\), greater than \(a+O(m)+\eta L\) for large \(a\) and small fixed \(\eta\). Hence \(k\ge .49\min(a,m)\), of order at least \(a\). The one-component transpose-shadow inequality at degree 4 gives \(kr/5\le wH\). For \(m\le a\) this is contradictory since the left is of order \(a^2b\) and the right \(O(ab)\). For \(a\le m\le.01b\) its left is at least \((.098+o(1))a^2b\) and the right at most \((.021+o(1))b^2\), again impossible.

Now take \(m>.01b\). If \(n_1\ge\gamma a\), for arbitrary small fixed \(\gamma>0\), use the pinned first-axis aggregate argument exactly as in G62. Its normalized \(n_1/m\ge(\gamma/2)a/b\), \(s_0=\Omega(a w/L)\), and rank test \(2d/(n_1 B)+2A/(s_0 B)=o(1)\) hold: \(r/N\to1\), \(d=O(b)\), \(s\ge (Q-1)w/(c/(c-L))\), and \(\beta\) is bounded below. A fixed shadow degree suffices, and \(a^2r/(bL)\) diverges. If \(n_1<\gamma a\), the normalized projection bound above and \(x>.01\) imply
\[
 x\le 1-1/\beta+O(\eta+\gamma)+o(1).
\]
All constants may depend on the compact aspect range but not on \(a\); \(\tau/\beta=1+O(\eta)+O(a^{-1})\). In the hard case \(e_0=\Omega(b)\) because \(x\le1/4+O(\eta+\gamma)+o(1)\). The transpose incidence now gives \(k\ge(1-\theta)a\) for any fixed \(\theta>0\) and large \(a\) (the contrary costs \(\Omega_\theta(am)\) versus \(O(b)\) in this range).

The exact upper radial excess, using \(H\ge v'(m-n_1)\), is
\[
 wH-\dim\mathcal U_J=(w-c)H+rm-\nu-\sigma
 \le(r-cv'+wv')m+(c-w)v'n_1 .
\]
As in G62, \(r-cv=-a^2+O(a)\), \(c(v-v')/a^2=O(\eta^2)+O(a^{-1})\), \(wv'/a^2\le 2\beta(1-x)+O(\eta)+o(1)\), and the last term divided by \(a^2b\) is \(O(\gamma)\). Hence the normalized upper excess is
\[
 x[2\beta(1-x)-1]+O(\eta+\gamma)+o(1).
\]
On \(0<x\le 1-1/\beta+O(\eta+\gamma)+o(1)\) this is at most \(1-1/\beta+O(\eta+\gamma)+o(1)\): in the unperturbed range the quadratic is increasing since \(3-2\beta>0\); the bounded perturbation follows by uniform Lipschitz control. If \(\beta\le1\) and the hard \(x>.01\) range is empty the argument stops sooner. The upper is strictly below \(1/4\) by a margin depending on \(\varepsilon\) when \(\eta,\gamma\) are fixed sufficiently small. The sharpened one-component lex estimate of G62 gives \((k-O(1))r/4\) as a lower bound for this same excess, i.e. at least \((1-\theta)/4-o(1)\) after normalization. Choose \(\theta\) after the other margins. This is a contradiction.

Thus no generic literal conormal exists. Interpolation of the nonzero full minor on \(0,\ldots,2abc\) in each coordinate proves the official bounded-grid witness in the stated band. Neither the full second layer nor all long-third formats are claimed.
