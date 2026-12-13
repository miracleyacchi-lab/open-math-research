# Binary certification of the (11,16,16) witness

There are 69 points. The first 53 provide 2279 tangent rows. The last 16 provide 688 rows, each with a single nonzero coefficient, verified directly. The coordinate triples for the last 16 points are (i mod 11,i,i) for i=0 through 15. The repeated first coordinates are permitted. The union of their supports has size 646. The certificate uses the actual mask and does not rely on this count as an assumption.

## Compressing the surviving equations

Use the flattening 256i+16j+k. All coordinates 272i+k with 0≤i<11 and 0≤k<16 have been killed by a unit equation. Remove precisely these 176 coordinates. Clip16.embed maps a new position s to s+16(floor(s/256)+1). The map is injective, and each original position is either hit or already killed. The packed integer operation in clip takes 256-bit segments beginning at 272i+16, concatenates them and truncates to 2640 bits. Clip16.at_bit proves agreement on every retained bit.

Clip16.clipped_value proves equality of the two linear evaluations by a sum over the image of the embedding. This accounts for the discarded coordinates. The mask of previously killed coordinates is compressed by the same map. Sweep16 uses a list of 62 groups of 35 original row indices. The initial equations imply all 2170 selected equations. Elimination on the shorter rows then forces every coordinate to vanish. Short2816.check uses kernel evaluation with no native computation rule. Fixed87.rank2816 applies the existing binary-to-integer-to-complex lift at the required rank.

## Scope

Fixed87.iff_left drops index 71 from the previous list of 88. This is index 89 in the original table. Two more Gram matrices and 396 rows are no longer required. The remaining sufficient test involves 262 local and 87 common products, comprising 131566 rows. Fixed87.exact_of_all remains conditional on the equality Fixed87.all = true. The independent numerical comparison of the earlier 89 profiles includes this entire list.

Compile Clip16, Sweep16 and Short2816 after Selected. Compile Fixed87 and ShortAudit after Fixed88 and Short2816.
