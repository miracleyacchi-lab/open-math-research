# Reproduction
Python 3 + NumPy; from this directory:
```sh
OPENBLAS_NUM_THREADS=1 python homogeneous.py 18
OPENBLAS_NUM_THREADS=1 python cover.py 5 12
OPENBLAS_NUM_THREADS=1 python cover.py 13 18
OPENBLAS_NUM_THREADS=1 python general.py
OPENBLAS_NUM_THREADS=1 python surplus.py 9
python audit.py
OPENBLAS_NUM_THREADS=1 python audit.py --rank
```
audit.py default reconstructs all expected progressions and block-type coverage from the exact arithmetic and recorded seeds/rank sums. --rank replays every seed exactly (the original runs already computed the recorded ranks). The original general.log had one failed first shape, independently handled by whole Y=6; general_repair.log contains the later progression certificates. general.py now directly applies that pinned exception and permits full-column ranks (does not insist that ordinary rows alone be independent). Replay by recorded seed avoids any change in which virtual seed is first successful. The exploratory files hom_zero.py/log and hom_constant.py/log show failures for simplified velocity architectures and are not used for proving positive cases.
