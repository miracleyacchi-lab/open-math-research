# Additional corollary independent of the Gale branch

For the original strict H3 dimensions with $c<L=a+b-2$, full H3 holds whenever
$$
 2b\le 3a \quad\text{or}\quad (a\ge27,\ b\le3a).
$$
This conclusion does not assume boundedness or any rank of a putative defect. It is derived using only the existing positive gates, the checked assignment lemma and exact projected Jacobian method of the bounded-rescue proof, not by claiming that failure of one obstruction type alone gives H3.

For $a\ge437$ this follows from the last section of BOUNDED_PROJECTION (which allows $b\le4a$). For $4\le a\le436$ enumerate $a\le b\le3a,\ b+1\le c<L$. The strict upper bound on $c$ is automatic, since $(a-1)(b-1)>L$ for $a,b\ge4$. Apply the positive filters of the bounded filter only when $t\ge2$, where $t\le a-1$ is the greatest index with $g(t)\le E$. Such an index exists since $E\ge\lfloor ab/2\rfloor\ge L$; $E\le g(a-1)$ since $r\ge b$. No bounded or contact inequalities and no restriction on $k$ are used. This leaves 178,428 format triples. The integral assignments via rescue discharge all but 775, and the script verifies each unassigned triple has $a\le26$. Of these 775, only 155 have $2b\le3a$. The other 620 are not needed for this corollary. Among the 155, exactly 43 already have the full projected Jacobian certificate from the last 80. The remaining 112 are verified by the same algorithm individually. No new assertion on the other 620 or unrestricted H3 is intended.

Replay with Node.js and Python NumPy. Export both functions from bounded-rescue.js by ending it with module.exports={leftovers,rescue}; save the projected matrix script as last80.py. Run node extra.js > extra.json, then python3 extra.py < extra.json. The exported one function uses precisely the same seed, prime field and verified full projected rank test. Format sizes here are $a\le21,b\le28,c\le45,r\le277$ in the additional 112.
