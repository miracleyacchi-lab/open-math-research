# Optional route generator, not a trusted proof step

In a fresh copy of this directory run:

    g++ -std=c++17 -O3 -march=native -o engine engine.cpp
    python3 compile_paths.py
    sha256sum -c GENERATED

This recreates ten Lean AOP source modules from the two supplied copies of
the original 42- and 83-key lists and six plus two separately chosen roots.
The input copies serve only for discovery: every residual roster equality is
checked on the original definitions in Lean. The output modules are typed
constructor DAGs, not solver axioms. No outgoing result is inferred from a
failed search. The generation run used GNU C++ with standard libstdc++.
The partial-sort tie order can differ across implementations; verify actual
generated Lean modules if changing platforms.

For a recursive state (a,b,c,R,x,y,z) set s=R(a+b+c-2)+ax+by+cz-abc.
A split on c at width w transmits R-r additional C-only labels to the
first side, r to the second. The search enumerates integral r,i,j such
that 0 ≤ (a+b-2)r + a i + b j − w(ab−R−z) ≤ s. It tries balanced cuts,
prioritizes equal children and reusable subproofs, and prunes the
branching factor when the largest dimension exceeds eight. This is a
heuristic for *finding* proofs, not a completeness criterion. Geometric
correctness comes from the checked Split26.route_sound, small_realized
and grid_of_realized theorems used in the actual Lean endpoints.
