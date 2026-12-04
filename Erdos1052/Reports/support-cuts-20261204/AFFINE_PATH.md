# Exact slack on a unary path

Let $p_0,\ldots,p_k$ be positive integers with $p_{i-1}+1=m_i p_i$, $m_i=2^{h_i}5^{w_i}$, $h_i\ge1$ and $w_i\ge0$. Define prefix products $M_0=1$, $M_j=\prod_{i\le j}m_i$. A direct iteration gives
$$
 p_0-1=M_k(p_k-1)+S,\qquad
 S=\sum_{i=1}^k M_{i-1}(m_i-2),\qquad
 M_k-1-S=\sum_{i=1}^k M_{i-1}.
$$
For a nonempty path,
$$
 M_k(p_k-1)+1+\sum_{i=1}^k M_{i-1}[2(h_i-1)+8w_i]\ \le p_0 < M_k p_k ,
 \qquad M_k=2^{\sum h_i}5^{\sum w_i}.
$$
The weighted slack follows from $2^{h_i-1}\ge h_i$ and $5^{w_i}\ge1+4w_i$. The upper bound is strict already at one step: $13+1=2\cdot7$ occurs in the ordinary subtree of known examples, so $13<2\cdot7$. At an all-two path the lower envelope $M_k(p_k-1)+1$ is attained. When $p_0$ divides a source $Y$, $M_k\le (Y-1)/(p_k-1)$ for $p_k>1$. For an internal path top, $p_0$ may only be a descendant, but is still bounded by its source's value. These budget inequalities alone yield no uniform bound on the exponents.

The prior [path-cofactor formalization](../joint-budgets-20261204/PathCofactors.lean) checks one affine update. [AffinePath.lean](AffinePath.lean) defines a full path inductively and proves the exact affine identity, accumulated multiplier, weighted lower slack and strict upper endpoint for every finite path. The final telescoping expression for $M_k-1-S$ follows by $M_i-M_{i-1}=M_{i-1}(m_i-1)$ and is tested directly in [integer controls](verify_affine_shared.py). [Kernel log](AFFINE_SHARED_KERNEL.txt).
