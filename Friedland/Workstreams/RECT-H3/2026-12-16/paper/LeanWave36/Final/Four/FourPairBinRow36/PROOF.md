# A simultaneous interpolation witness for the full G layout

For paired input the G side uses k+1, l+1, m+1, and J=D+1 derivative blocks. The two capacity inequalities in Flex follow exactly from the positive gap on the other side and the remaining G budget. Also m−l≥4 follows from the strict slack bound. Hence D+2 columns lie strictly before the reserved direct bin, including its possible first partial column.

For general Flex data the reserved direct bin J is complete: (J+1)m<kl. Pick the m slots of absolute positions Jm,…,(J+1)m−1. At the Fourier specialization tᵢ=uᵢ^l and zᵢⱼ=uᵢ^j, where the uᵢ are distinct mth roots of unity, multiplying each row by uᵢ^(l·start(m,l,J)) changes these m columns into the ordinary Fourier readout, since uᵢ^(Jm)=1. Its kernel is zero. As the block is square it is onto, and inserting the solution on the selected slots gives every target vector at the reserved bin.

Intersect the nonzero-minor conditions for this square block, full ordinary bin interpolation and distinct nonzero regular nodes. Both rank conditions were verified at the same special node values and with the same z. In particular neither repeated powers at the Fourier specialization nor integer boundary slots produce an extra assumption on the final data.
