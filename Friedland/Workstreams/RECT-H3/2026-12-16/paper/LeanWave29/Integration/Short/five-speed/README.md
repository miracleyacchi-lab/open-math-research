# Deterministic resource-saving front end

This folder is a sibling of five-tools. It is not a kernel dependency.
The normal verifier accepts only literal packed products. The generator
does not use a native decision, assert an axiom, or load generated code
into the proof checker.

Compile the optional accelerated GF(5) solver:

    c++ -std=c++17 -O3 five-speed/inverse5.cpp -o five-speed/inverse5

For a fresh shape, in an empty temporary directory, for example:

    p=12-49-54
    python3 ../five-speed/compact_gen.py ../five-tools/seeds/$p-K*.in ../five-tools/seeds/smallchar-5-$p.log
    python3 ../five-speed/five_slim.py $p

The accelerated solver uses the same leftmost-pivot policy and independently
checks the complete product after elimination. To compare, replace
compact_gen.py by the original five-tools/orbit_five28.py and run in a
separate empty directory. This expansion is repeatable, not a request to
trust either solver.

Use five_slim.py only on 12-49-54 and later shapes. It marks *data* as
noncomputable, avoiding compiler code generation for labels and inverse
tables needed only in proof reduction. The terminal proof does not change.
For 10-133-136, 10-154-155, 12-120-124 and 12-139-141 it also uses
OrbitCompactFive28: the same inverse words are stored internally as 3-bit
digits and expanded by kernel reduction before the identical 12-bit mask
and product tests. The old and new encodings do not introduce any trusted
reflection of a numerical search.

Each package's ORDER and SHA256SUMS control actual verification scope.
This generator may emit candidate modules beyond that scope. Until a
terminal Grid module has a verified package, the corresponding shape
is not claimed as a proved grid witness.
