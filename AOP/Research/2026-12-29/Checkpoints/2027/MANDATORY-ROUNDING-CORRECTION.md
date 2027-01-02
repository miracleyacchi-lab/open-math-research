# Mandatory correction to the immutable intermediate-seam source

This companion corrects one unnecessary, false rounding sub-bound in §2 of the original immutable source SHA256 ca46efd64699037a07748cb8df5802956e15fdfb16572aee34df0b581c78716f.

The sentence “the lower follows C>=2(A+B), MC/S> (8/3)AB-1 and A>=3B” is to be replaced by this exact sufficient argument:

Since C>=2(A+B) and G=A+B+1, we have C>=G and hence C/S>=1/2. Therefore MC/S>=M/2=2AB>=6B^2. Either literal adjacent R is at least 2AB−1>=6B²−1>1.33B². This is the only lower bound used in all later exterior budgets. The unnecessary estimate MC/S>(8/3)AB−1 is withdrawn. The theorem scope, upper bound R<=3AB+1, all local actual high-population rank proofs and all other phase and aggregate capacity inequalities remain unchanged. The actual C upper guard also gives S<=4A exactly as stated.

No rank computation or original-source overwrite.
