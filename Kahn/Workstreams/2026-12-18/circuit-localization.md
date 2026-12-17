# Circuit localization (partial; not Lean checked)
Use normalized column setup from previous notes. Let b_i be images modulo W and lambda the unique relation, C=supp(lambda), with sum lambda_i !=0. For every proper subset I of [s], if G product_{i in I} B_i=0 then C is contained in I: otherwise the b_i in I are independent and minimality applies. Conversely no claim that containing C implies vanishing. In particular every subset of size < |C| has nonzero product, and at degree h<=s-1 at least binom(s,h)-binom(s-|C|,h-|C|) products are nonzero (second term zero for h<|C|). Every inclusion-minimal vanishing subset contains C. If |C|=s, every proper subset is nonzero.

For any vanishing subset I of size k>=2, put J=[s] minus I, H=product_{j in J} B_j, E=e_{|J|-1}(B_J) with e_{-1}=0. In S/K, e_k(B_I)=0. Expanding the full e_{s-1} and e_{s-2} by the partition gives H e_{k-1}(B_I)=0 and H e_{k-2}(B_I)+E e_{k-1}(B_I)=0. Multiplying the latter by H yields H^2 e_{k-2}(B_I)=0. These identities generalize the pair case, but do not imply H^2 !=0 or cancellation; no complete exclusion follows.

If |C|=1, say b_i=0, then all other b_j form a basis. The earlier no-individual-annihilator lemma implies B_i is in W but not K. Thus a zero image in the quotient is not itself an annihilating form.

No literature search or Lean verification in this checkpoint. No complete proof.