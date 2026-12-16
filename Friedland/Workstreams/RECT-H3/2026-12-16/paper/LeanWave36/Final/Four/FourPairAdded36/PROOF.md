# A split chart with prescribed complement

Let R be a linear map with a specified section r. Take an actual coordinate basis of ker R using rank-nullity. The coordinate projection out is the coordinate map applied to w−r(Rw); ins embeds kernel coordinates, and pin is exactly r. This gives a split map to the new middle coordinates, onto by direct substitution. Annihilation of a spanning family after this change implies annihilation of all vectors.

For a second such chart on the coefficient axes, the array back(x,h) represents the functional on each third basis coordinate obtained by applying x on the regular coordinates and h on the split coordinates. The identity back_test holds on every pair of input vectors, and back_zero follows by evaluating on every embedded regular basis vector and every pinned basis vector. The construction does not take rank preservation of these maps as an extra hypothesis.

# Scalar columns from individual labels

The ordinary map has the reserved m outputs and m blocks of J+1 remaining outputs. Rank-nullity gives cokernel dimension (J+2)m−kl, at least δ. Its composition with the reserved projection is onto. At each label the probe on the front coordinates is onto, so columns concentrated at one label span the entire kernel of that reserved projection. Apply the joint cokernel selection theorem to get δ independent directions aₛ whose selected columns remain independent modulo the ordinary image. The legal coefficient uᵢₛ is simply 1 when label i was selected for direction s and 0 otherwise. Distinct directions may use the same label.

The anchor probe is square and onto, hence injective. If a functional on the δ selected coordinates vanishes on these anchors, injectivity forces its weighted sum of the independent aₛ to be zero; independence kills the functional. Thus the selected map on the anchor space is onto. A right inverse gives a linear section R on which the weak projection vanishes and the selected strong projection is the identity. No further genericity statement is needed to realize these particular directions.
