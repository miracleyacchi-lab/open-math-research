# Six extreme remainders at the exact rank

Write m=c−b−2 and let r=b mod (m+2). For the strict a=4 problem, m≥2,
the exact rank condition expected 4 b c = 2b+m is equivalent to
m(m+4)<2b+m+4 by long_rank_iff, hence also to (c−b)(c−b−1)<2b+6.

* For r≤2 use the previous TailActual.Skip.band_grid.
* For r=m+1 use the top residue from that same theorem.
* For r=m use Odd.second_top_complete, including the short quotient.
* For r=m−1 and m≥3 use Coupled.third_top_complete. If m=2 this
  residue is already ≤2.

Since r<m+2 those five routes suffice whenever r≤2 or c−b≤r+3.
In particular the six extreme residues are treated at once on the
original b,c parameters. The selector also retains all other cases
in TailActual.Skip.Band, independently of whether this rank test holds.
All conclusions use the original GridSpan at the expected rank.
