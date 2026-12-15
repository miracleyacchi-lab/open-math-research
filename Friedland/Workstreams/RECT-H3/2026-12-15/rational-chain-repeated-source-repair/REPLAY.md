# Reproduction
Python 3 + numpy. Copy G39 pinned folder as sibling h3_g39 (see DEPENDENCIES.md).
From parent:
    python h3_g56/gates.py
    python h3_g56/chaincheck.py
    OPENBLAS_NUM_THREADS=1 python h3_g56/check.py
gates.py tests explicit fixed-ray width arithmetic, not rank. chaincheck.py tests rational direction products, not tangent rank. check.py constructs one actual normalized block of the cyclic global schedule at each listed dimension, uses shared Y and v with genuine derivatives and ordinary export differences. It checks high inactive ranks, all low retained ranks, and the residual high-export matrix over GF(1009). Optional --extended adds a long fifth case; only four completed checks are in check.log. Original unnormalized full tensor tangent rank is NOT computed in this script. The universal theorem uses the paper proof including simultaneous generic block lifting, not extrapolation from finite scans.
    cd h3_g56 && sha256sum -c SHA256SUMS
