# Actual grouped path kernel — RECT-H2 stage 18

Pinned source: 206ad431a75f4703acdeecdc1884b18822918bd3 §3.1 and §3.2. Base a33a40540d5c54e1b5592a4f2ff3164c1e88408a.

GroupedPathKernel.lean implements the literal decomposition of the actual two-moment linear map into canonical path pairs, as a linear equivalence of the entire kernel with the product of individual kernels. The already kernel-checked PathDimensions.kernel_dimension gives kappa = sum_(g,h) max(0,s_g-t_h). Ordered lengths yield zero kernel in the first direction and exact sum of differences in the reverse direction. This is a source candidate pending strict CI, not the geometric open conditions or unconditional H2. The paper's actual diagonal evaluation injectivity, simultaneous realization, general structured repair and all five PaperGates still need to be connected. Square files untouched; no official submission.
