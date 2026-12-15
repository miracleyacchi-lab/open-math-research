# Optional multi-line variant of the local Grassmann cut

Under the notation of the local Grassmann cut one may replace its line tests by the following. Choose positive integers \(t,v,q\) with \(q\le\min(M,v)\), \(v\le H\), \(t\le r\), and retain either axis independence condition of (4). Suppose
\[
        tq s_*>v y,\qquad
        t\max(0,H-M-v+q)\ \le\ \lfloor v/q\rfloor(H-v).
\]
Then (5) is necessary with \(e_0=tq-v\) and the same \(R_0=N-f(t)+1\).

**Proof.** In the automatic case \(v+M\ge H+q\) all intersection dimensions are at least \(q\). Otherwise let \(D=H-M-v+q>0\), and in the coordinate proof of (4) replace \(\ell_i\) by \(q\)-planes in \(V\) such that every \(\lfloor v/q\rfloor\) are in direct sum (use \(q\)-element batches of full-spark vectors). Replace the \((M-1)\)-planes by coordinate \((M-q)\)-planes of \(Q\), now with \(D\) omissions each. Each coordinate is omitted at most \(\lfloor v/q\rfloor\) times. The smooth rank stratum now has \((v-q)\)-pivot and the normal map imposes \(qD\) entries per mark. It is surjective by the same coordinate argument. Properness therefore gives intersections of dimension at least \(q\) for the original arrangement.

Select bases of \(q\)-subspaces of those intersections. Order the resulting \(tq\) vectors and take the shortest prefix of length \(u\) with \(us_*>y v'\) where \(v'\) is its actual span dimension. Then \(u-v'\le\lfloor vw/s_*\rfloor+1\le tq-v\). The same dimension argument gives the tensor relation with coefficient span at most this size. At each mark the chosen directions are independent, so the expansion cannot vanish modulo the selected radials, by the axis argument. Apply the rest of the proof of (5) with the (at most \(t\)) marks supporting nonzero coefficients. In fact one may strengthen \(R_0\) to \(N-f(t)+e\): the outside coefficient vectors span the whole \(e\)-space, as otherwise contracting against a nonzero annihilating functional on that space would give a nontrivial dependence modulo selected radials. Their \(e\) independent coordinate rows then lie in the kernel of the matrix of outside products projected away from the \(d\) supported pair tangents. This matrix on the nonzero outside support has rank \((a-d)(b-d)\) by genericity, so at least \((a-d)(b-d)+e\) columns are needed. This last improvement holds also for \(q=1\).

The role of \(q\) is to increase the number of cut directions without increasing the number of selected labels, which matters for the axis thresholds and the retained old count.
