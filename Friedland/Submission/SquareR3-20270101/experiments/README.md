# Square H2 certificate experiments

The rank search is an external precheck. Only per-file acceptance by the pinned OMA checker establishes a submission.

For binary certificates, compile rank.cpp with g++ -O3 -shared -fPIC -o rank.so rank.cpp. Run python distinct.py > /tmp/distlog and python broader.py in a clean directory. The former chooses coordinates without replacement separately for each factor. The latter uses 14-bit pivot indices for dimensions between 8192 and 12000. The saved distlog records a, m, row dimension and Python seed. One repeated (14,26) entry is a repeat trial.

For (11,441) and (13,781), copy compact.py, buildcompact.py and algo to ../sparse. From the parent of sparse run python finite/sparse_grid.py sparse, create compact, then run python compact.py and python buildcompact.py inside sparse. The generated files in compact correspond to compact/proofs here. The elaborator computes a candidate inverse over F1009. Each sparse product row is separately verified by the kernel. The computation that proposes the candidate need not be trusted. The original coefficient arrays and product checks are retained.
