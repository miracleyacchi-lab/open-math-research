# Transporting weighted batches before taking the common open set

For each batch k one may use a **different** equivalent coordinate set P_k
and permutation of the m mask colours. Its model has labels P_k ⊔ Fin m.
The coordinate equivalence must respect all colours after permutation, and
every row active for the model batch must go to a global active row whose
entire weight vector on the batch agrees. No condition is imposed on excess
global rows, and extra rows do not count in the model.

Conjugation of a mask along the coordinate permutation is exact. The
dependent index none is fixed by the option equivalence; thus the negative
sum of every colour is preserved. Conjugation of each test follows by the
three established reindexing identities, including all off-diagonal divided
differences. Pull the tested linear functional back to the local coordinates.
Equality of the batch weights permits killing it there. Since the coordinate
map is onto, it vanishes on the actual coordinates too.

The local kernel condition must be witnessed for every pair of injective
slopes and eigenvalues. Pull a common chosen global pair back to each local
model, pass its kernel witness to a nonempty principal open, then pull the
polynomial back along the full shared-variable equivalence. Only after this
step do we use the weighted global theorem, which intersects the opens on a
single common parameter space. Thus there is no assumption that independently
specialized local parameters agree. The conclusion is genuine GridSpan under
the displayed atlas, anchor, cover, support, width and size assumptions.
No claim that such an atlas exists for arbitrary data is made here.
