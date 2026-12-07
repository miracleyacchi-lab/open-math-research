# Primary-literature scope audit, 2026-12-07 JST

This was a targeted primary-source search, not an exhaustive review of every publication. It found no published theorem closing the whole Friedland conjecture or automatically resolving all remaining odd square anchors.

## Exact conjecture and classical inputs

Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777v5, Conjecture 5.1, asks for the expected complex generic rank in the ordered critical range, excluding `(3,2p+1,2p+1)`. Section 5 records square first-factor-three and first-factor-four families, cubes, and special perfect-format theorems with additional hypotheses. Corollary 6.4 proves the critical boundary.

Source: https://arxiv.org/pdf/0805.3777

Bruzda–Friedland–Życzkowski, *Rank of a tensor and quantum entanglement*, arXiv:1912.06854v4, §§4.4–4.5, restates the conjecture and reports numerical evidence through dimension 20. Its cited established small-first-factor statements are square families. The broader wording “known for first factor <=4” on the current formal-conjectures HTML is not justified by those cited passages alone.

Source: https://arxiv.org/pdf/1912.06854

Abo–Ottaviani–Peterson's induction theorem provides auxiliary partial-tangent statements and same-parameter specialization methods. It does not establish every balanced three-factor format. The published paper retains a general conjecture and includes exact abundance conditions on induction inputs.

Source: https://www.ams.org/tran/2009-361-02/S0002-9947-08-04725-9/S0002-9947-08-04725-9.pdf

Lickteig's original cube theorem and perfect-format divisibility conditions can be checked directly in *Typical Tensorial Rank* (1985), especially Theorem 3.3, Corollary 3.4 and the cubic-shapes section.

Source: https://people.tamu.edu/~jml/lickteig.pdf

## Recent results and exact applicability limits

Blomenhofer–Casarotti, arXiv:2312.12335v2, Theorem 1.1, bounds the generic rank of an invariant cone of dimension `d` in an ambient irreducible module of dimension `N` between `N/d` and `N/d+d`. Its nondefectivity guarantee stops below `N/d-d`. This leaves an additive uncertainty and does not force Friedland's exact ceiling.

Source: https://arxiv.org/html/2312.12335v2

Abo–Brambilla–Galuppi–Oneto (2024) proves nondefectivity of Segre–Veronese embeddings when every degree is at least three. Ordinary Segre has multidegree `(1,1,1)` and does not meet that hypothesis.

Source: https://arxiv.org/abs/2406.20057

Conca–De Negri–Stojanac (2020) concerns the triple Segre with vector-space first dimension two. Its characteristic-free result is not an arbitrary-first-dimension theorem.

Source: https://www.numdam.org/item/ALCO_2020__3_5_1011_0/

## 2026 concise-secant route: useful reformulation, no new fiber estimate

Jagiełła–Jelisiejew, arXiv:2604.24879v1, §1.5.2, still describes general Segre nondefectivity as open. Its projective concise secant has a map `rho:cσ_r→σ_r` and source dimension `r(a+b+c-2)-1`. The authors propose degenerating fibers to study nondefectivity. Lemma 4.23 states the generic-finiteness equivalence below the critical floor.

Source: https://arxiv.org/html/2604.24879v1

An inference relevant at the expected rank is as follows. Put `r0=ceil(abc/(a+b+c-2))` and `delta=r0(a+b+c-2)-abc`. A bound `dim rho^{-1}(T)<=delta` on one **entire** nonempty fiber would force the image to have ambient dimension, by the fiber-dimension theorem. When `delta>0`, demanding a zero-dimensional fiber is the wrong dimension count. This inference supplies no explicit tensor with the necessary bound; controlling boundary components is still the substantive missing step. It is not a stronger ready-to-use input than the present actual tangent construction.
