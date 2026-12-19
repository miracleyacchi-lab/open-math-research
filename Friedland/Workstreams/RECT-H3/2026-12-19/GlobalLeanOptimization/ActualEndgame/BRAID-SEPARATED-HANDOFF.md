# BRAID separated normalized core

Source: d367950139538e540e52769a5f49dd9bf3ef0db7, BRAID.md §2 and BRAID_WINDOW.md §1 (see previous connector audit SOURCE-PINS.txt). This scratch works over any field.

Given a fixed independent coefficient row list W in the ones kernel, left-invert its linear-combination map to obtain G. Pick the projected middle column Y_i=(1,G(e_i)). Then every W row s evaluates to (0,e_s) on the same Y. Put the actual velocities v_i=t_i. The literal normalized off-diagonal derivative at evaluation i is (0,e_s)-w_s(i)Y_i. Adjoin the available ordinary Y_i; the resulting frame is independent by elementary coefficient recovery. Choose actual z_i to be distinct coordinate units. This proves injectivity of the whole rectangular normalized system in that model (ordinary and difference rows), without CUBEROOT, for d+1≤K and p≤ℓ°; read the dimensions from the target and embed the constructed working width. The verified type does not assume per-label injectivity.

Example covered by these geometric local premises when the original row readback is done: (25,100,185), rank 1502, all 25 receivers; receiver 0 has p=44, d=21, working width≥22, ℓ°=50. This is not a global SpanAt/GridSpan for this format: still prove that the raw divided-difference matrix specializes to these columns at each allowed slot, plus common-parameter readback and all the other receiver slots. The cubic and G52B local ranges are separate.

From workspace root: `bash /tmp/h3-braid-core-audit/replay.sh "$PWD"` writes only scratch artifacts; the checked source is ActualSeparatedCore.lean.
