# Exact obstruction for equal-grid coordinate-only ordinary splitting at balanced critical ranks

2027-01-01 JST. This is a structural limitation of a particular proof strategy, NOT a tensor rank defect or an AOP counterexample. Motivates actual noncoordinate mixing beyond exact marked leaf classification. No numerical computation.

Consider parent actual core widths D_i=d_i L_i (i=1,...,k), chosen equal-width physical split into L_i slabs of width d_i in each core factor, last factor width C left unsplit. Block grid size M=∏ L_i. Assign arbitrary nonnegative integer ordinary owner counts t_b to actual core coordinate blocks. Let R=Σ_b t_b total owners. Specialize each pure owner to assigned physical core block, last factor unrestricted. The actual owned local ordinary tangent has width (C+G_0), G0=Σ(d_i−1). Each owner in a different coordinate block along one axis i supplies a genuine full d_i-axis auxiliary in this block. Therefore local NOMINAL raw budget
    raw_b = (C+G0)t_b + Σ_i d_i Σ_{b' in i-line(b), b'≠b} t_{b'}
          = (C−k)t_b + Σ_i d_i (J_i t)_b,
where J_i is line-sum operator including own cell. Define real symmetric operator (mathcal M=(C-k)I+sum_i d_i J_i). Row sums all S=C+Σ(D_i−1) parent affine tangent width. Each J_i positive semidefinite, since (x^T J_i x=sum_{i	ext{-lines}}(sum_{bin line}x_b)^2ge0). If C>k, (mathcal M) positive definite with lower bound C−k. All local ambient dimensions identical (N_b=Cprod d_i); parent N=M N_b. Actual direct supported span rank at most sum min(raw_b,N_b), whether or not local exact.

## 1. Perfect parent: uniform owner count necessary

If R S=N (true perfect physical format), then Σ raw_b=N. To attain full actual ambient in this supported coordinate specialization, every block must have raw_b≥N_b; because total equals N, forced all raw_b=N_b. Invertible operator (mathcal M) gives unique real solution (t_b=N_b/S=R/M) uniform (constants eigenvectors with eigenvalue S). Hence if R/M not integer, NO coordinate-only equal-grid allocation can prove full at perfect count, even if every local mixed marked rank problem magically solved. Actual generic tensor may still have expected rank via noncoordinate deformation or different physical splits; not a defect assertion.

## 2. Binary rounded rosters near true adjacent

For rosters with t_b equal floor(R/M) or ceil(R/M), let f∈(0,1) be fractional part of R/M, x_b=t_b−R/M ∈{−f,1−f}. Then Σ x=0 and squared norm M f(1−f). Define local signed room q_b=N_b−raw_b, parent room Q=Σ q_b=N−RS. Since (mathcal M) row sum S, q_b=Q/M−(mathcal M x)_b. Thus
    (C−k) M f(1−f) ≤ x^T mathcal M x = −Σ_b x_b q_b.
For true lower critical (raw under subabundant), if all block raws≤ambient q_b≥0 (necessary for actual raw independence of this coordinate supported system), then RHS≤ f Σ q_b=f Q. If C>k divide positive f:
    (C−k) M(1−f) ≤ Q.
At true lower nonperfect Q<S. For true upper critical (ambient), if all local raws≥ambient q_b≤0 (necessary for full ambient of coordinate supported system), RHS ≤(1−f)(−Q), so
    (C−k) M f ≤ −Q < S.
Thus with many actual blocks and C comparable to parent width, a nontrivial rounded owner fraction away from0/1 cannot meet same-sign local room criteria near true critical. This explains why changing integer allocations only cannot generally complete balanced cases; noncoordinate actual physical transfer required. Bounds only necessary and only for the stated equal slabs/rounded roster (no inference of defect or all possible splits failing). General nonuniform roster version is x^T M x≥(C−k)||x||² and upper bounded by negative/positive extreme x times total same-sign room, but no sharper universal count conclusion asserted.

This is fully symbolic, independent of any unresolved marked local geometry. No H3/Lean.
