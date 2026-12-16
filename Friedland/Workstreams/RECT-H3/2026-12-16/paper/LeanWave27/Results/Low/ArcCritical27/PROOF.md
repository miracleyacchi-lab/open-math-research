# Arcs for the incomplete colour turn

Let c=b+m+2, b=(m+2)n+r. The earlier multi-owner fan assumes integers
s≥1, d≥2, u≥0 with r=2s+u, r+d=m+2, ds≤m, du≤r. A pure bucket needs
s marked pair owners, one in each designated colour; each singleton uses
a distinct physical sender from the tail. Old uniform allocation required
2m≤n in order to put all owners in a fresh ordinary block. We replace it by
**m≤2n**, including ordinary blocks that are shorter than a full turn.

Write n=qm+w, 0≤w<m, and h=min(s,m−w). For each j=0,...,d−1 choose
pure slot −hj in Z/m; the slots are distinct because 0<h and dh≤m. For the
x-th pair, 0≤x<s, give this slot the following colour and ordinary seat:

* if x<h, colour D=m−1−(hj+x), seat mq+D;
* if h≤x, colour D=d(x−h)+j, seat m(q+1)+D.

All ds colours are distinct. The first part lies in the last dh colours,
the second part strictly below m−dh. All seats lie in [0,2n).
For the first part use m≤2n if n<m and mq≤n otherwise.
For the second part h=m−w, hence D<m−dh≤2w−m since d≥2.

The ordinary carry at slot −hj and column i<n would be at seat
m floor(i/m)+((i−hj) mod m). Collision with the first part would force
floor(i/m)=q and i mod m=m−1−x≥w, impossible. The second part is after all
carry blocks. Thus every owner is physically distinct from all old core
donors and all receivers in its slot. Extend the injection on selected
colours to a permutation of all colours, and similarly for the pure slots.
Apply these permutations to the old common tail colouring and marking.
This preserves the tail-owner omission, singleton-sender colours and all
marks; the extra owner rows lie strictly outside the tail. This produces
Fan.Route and TailActual.Route for all slots with a **single global chart**.
Fan.slices supplies the actual integer-grid conclusion.

For d≥3 one has r<m. If m≥2n+1, then
2b+m+4 ≤ (m−1)(m+2)+2(m−1)+m+4 = m(m+4),
contrary to the critical rank test. Thus every such Plan now works at
the exact critical rank without any quotient restriction. In particular
for r=m−1, d=3 and m≥3, take s=floor(m/3), u=m−1−2s when m mod 3≠2.
The other residue class is not claimed by this packet.
