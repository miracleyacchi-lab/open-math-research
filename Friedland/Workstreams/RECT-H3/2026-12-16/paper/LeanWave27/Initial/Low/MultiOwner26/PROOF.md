# A fan of arbitrarily many distinct owners

Fix a four-row problem with c=b+m+2, b=(m+2)n+r. Let r=2s+u
and d=m+2−r, with s≥1, d≥2, ds≤m and du≤r. Assume n≥2m.
The Q positions in the tail are exactly r physical coordinates. Give an
extra ordinary mark to each of r buckets (the two ordinary buckets and
the dependent buckets j≥d), leaving d pure buckets.

In the local proof for a pure bucket j<d, there are s pair owners,
in colours j, d+j, ..., (s−1)d+j. For each of u singleton coordinates
there is a physical sender in colour dt+j, t=0,...,u−1.
The owner and singleton sets of colours may overlap; the corresponding
**physical labels cannot**. Each owner is chosen in the old ordinary part,
in a fresh block above the carried rows, using the existing fresh-index
lemma. The singletons come from the new tail. Both the colour table and
the global marked buckets are chosen once: dependent label D goes to
bucket D mod d. Hence all owner and sender marks for j are available at
j. The ds and du bounds guarantee that all addresses exist and all the
maps needed within a bucket are injective. Different buckets may and need
not have disjoint local row supports; no separate tangent systems are
concatenated.

In each pure bucket the old short Cauchy systems, or their one-column
extensions at a singleton colour, first kill every inner row and the
singleton coordinates. Old pairs clear by the original two tests.
At that point the colour mask of the negative relation for a marked
owner restricts to minus the characteristic vector of **its own** pair.
The two remaining tests are the sum of that pair and the sum weighted by
the two distinct eigenvalues. Both entries therefore vanish. This works
for arbitrary finite owner count; no argument by tested sample sizes is
used. In the other buckets a swap exchanges the tail owner and a fixed
excluded position in order to give a direct injection for the extra
senders. Fan.slices then takes one common nonempty open chart for
the local tests and uses the actual integer-grid bridge.

For the second largest residue r=m choose d=2, s=floor(m/2), u=m mod 2.
For the third largest residue r=m−1 take d=3, s=floor(m/3), u=m−1−2s;
the two capacity conditions hold for m congruent to 0 or 1 modulo 3.
These conditions and the exact critical rank are discharged in Lean.
