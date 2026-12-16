# Resume from the checked moving-exclusive chart

This directory contains only kernel-checked sources. The drafting files in
the parent directory are not proof artifacts. In particular, OverlapWitness,
SwapModel, and ReadProbes have not established an actual full overlapping
block yet, and no disjoint paired-block chart has been produced.

The continuing construction is:
1. Use the three checked `SwapChart.common_chart` square blocks. Complete a
   coefficient map by adjoining a projected omitted-slot component. It is
   injective (outside chosen slots the projected coordinates vanish; inside,
   the checked block kills the remaining values) and is a square isomorphism
   after reindexing along the range/complement split. `SwapIso` drafts this.
   If dependent definitional unfolding in the common-coefficient lemma is
   costly, define the codomain using *one fixed* `D.chosenBoth hx hy`, independent
   of the exclusive index, and compare individual product-matrix entries with
   a lemma taking explicit equality of the stamp.
2. Make the common actual old core with omitted graph readouts at the common
   stamps, never on either the switch or the anchor. `SwapModel` drafts its
   decomposition and the pointwise equality between sums of actual normal
   forms and the completed coefficient map.
3. The projected transfer between the pivot and each exclusive is the
   already checked `SwitchLinear.pivotChange`. The probes at those exclusives
   are `probe` and satisfy `probe_apply`. The already checked previous
   `DoubleReadout` implements both in one genuine appended row. The appropriate
   second vectors are linear combinations of target color-2/3 representatives
   plus a correcting multiple of the pivot column and minus the supported
   exclusive column; this enforces sum zero, diagonal -1, and cross zero.
4. For an overlapping receiver block, write its normal coefficients as v_i
   (all ordinary marks plus exclusive i); the pivot form gives two coordinates
   u. The base code sees E_i v_i + E_p (single u)=0. The appended row makes the
   i-th probe of the exclusive coordinates vanish. By probe_apply, u_i=0
   for each i; all v_i and forms vanish. Draft `OverlapWitness` expresses the
   two actual weighted equations directly.
5. To pass from overlapping to disjoint lists, use the previous checked
   `PivotLines` after obtaining the needed rank-open dimensions of the actual
   normal spaces and m-list sums. The current RankOpen draft gives a reusable
   general rank-open lemma (via a fixed projection onto the explicit witness
   image), not yet a completed pivot chart.

Minimum structural assumptions of this source routing: a>=5, m>=9, b>=m+2,
a+b=2m+1. The odd shortfall for a>=5 already excludes b=a+1 and b=a+3 by the
verified OddNear/odd slack results. The possible small arithmetic residue is
separate; no finite-scan observation here is claimed as a proof.
