# Addendum: finite index range for the high-index dependent branch

2026-12-17 JST. This is a direct consequence of PROOF.md, not a complete solution.

Under the hypotheses of the shifted square-class theorem in PROOF.md, suppose 7<=i<=10.

If p>=128, the elementary growth estimates and Bernoulli's inequality give
 N >= 2p^(2i-1)(1-3/p)^(2i-2)
   >= 2p^(2i-1)(1-54/p) > p^(2i-1).
Combining this with N<11664*p^12*q^9/d^8 gives p^(2i-13)<11664*q^9. Put c_i=(2i-1)/(2i-13)>0. Then N<4*(11664*q^9)^c_i.
For q>=5, q^3<=(q-3)^7 (true at q=5 and q^3/(q-3)^7 decreases thereafter), and 11664<2^14<=(q-3)^14. Therefore N<4*(q-3)^(35*c_i).
On the other hand N>=2q(q-3)^(2j-2)>2(q-3)^(2j-1). Since q-3>=2, comparison yields 2j-1<1+35*c_i, or j<1+(35/2)c_i.

For p<128, N<4*128^(2i-1)=2^(14i-5) while N>=2q*(q-3)^(2j-2)>=2^(2j+1). Hence j<7i-3.

Combining both ranges gives the absolute necessary caps:
 i=7: j<=228;
 i=8: j<=88;
 i=9: j<=60;
 i=10: j<=66.

Thus the dependent branch with i>=7 has only finitely many possible pairs of indices. This does NOT assert that the parameters are effectively bounded or that the remaining index pairs have no solutions. With the earlier fixed-index finiteness theorem, this gives finiteness in that high-index branch, subject to independent verification of that earlier paper theorem.

Other methods reviewed: the moving-target Subspace Theorem of Ru--Vojta (Inventiones Mathematicae 127 (1997), 51--65), https://math.berkeley.edu/~vojta/bib.html , and Evertse's survey https://pub.math.leidenuniv.nl/~evertsejh/jhe2.shtml . The fixed-number-field and nondegeneracy assumptions of the usual moving-target theorem are not automatically satisfied when p,q and their quadratic fields vary. No general finiteness claim is inferred from it here. The independent square-class branch and the small-index dependent branch remain open.
