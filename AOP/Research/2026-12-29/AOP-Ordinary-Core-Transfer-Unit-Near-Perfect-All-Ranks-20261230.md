# Unit near-perfect secant dimensions from one ordinary core rank

30 December 2026 JST. Exact arithmetic corollary of AOP-Projected-Core-Ordinary-Secant-Gale-Bin-Transfer-20261230.md, SHA256 b5e87296b6368cdbf97b0f5b9ee7a7b346253a830e50d603aab804f0326809fe. It inherits that proof candidate's audit status. No recomputation of original core ranks.

Let a product Segre core X have vector ambient dimension N and projective dimension L≥2. Append actual last vector dimension c≥2. Suppose there is t≥1 with the ordinary core tangent rank at t+1 genuine marks expected. If |N−(t+1)(L+c)|≤1, then all secant ranks of the appended product are expected. The statement follows by checking precisely the floor and ceiling of its critical rank; not a claim of perfectness beyond this arithmetic scope.

Put p=(t+1)c and δ=N−(t+1)(L+c). The critical real value is p+δ c/(L+c). The core rank t+1 is in the subabundant regime under |δ|≤1, since N−(t+1)(L+1)=(t+1)(c−1)+δ≥1; all smaller ordinary core tangents are therefore independent by deletion. The proof instances below all satisfy r≤N−L−1 because their f=N−r−L are positive; tL−1≥1 where needed. The number of last-axis Gale rows is h=r−c.

* δ=0: The unique critical integer is r=p, f=tL, h=tc. Use the exact integral donor lemma (original core rank t+1, both signs coincide).
* δ=+1: r=p is floor with f=tL+1 and h=tc; t-private donor surjectivity applies. r=p+1 is ceiling with f=tL and h=tc+1; integral donor injectivity applies. Both use the same original ordinary core rank t+1, or its deletion where smaller.
* δ=−1: r=p−1 is floor with f=tL and h=tc−1; integral donor surjectivity applies. r=p is ceiling with f=tL−1=(t−1)L+(L−1) and h=tc; the fractional endpoint injectivity condition selects exactly t rows and original ordinary core rank t+1. The t−1=0 case uses genuine core rank two directly, as allowed by the donor lemma.

All rank guards t+1≤r for the needed integral instances hold because c≥2 and r≥(t+1)c−1≥2t+1≥t+1. Generic tangent independence at floor descends to smaller ranks by deleting actual marks, and ambient filling at ceiling ascends by adding actual marks. This turns the two exact vertices into the asserted all-rank statement for each such appended format.

For reference a wider one-sided gate follows without additional geometry: if 0<δ<L and δ c<L+c, the true floor is p with f=tL+δ and h=tc, so the same core rank proves that floor by donor surjectivity. If −L<δ<0 and |δ|c<L+c, the true ceiling p has f=tL+δ and h=tc and follows by the endpoint donor injectivity using original core rank t+1. The entire complementary fractional band still requires shared residue coupling; no opposite rank claim is implied outside the unit case.
