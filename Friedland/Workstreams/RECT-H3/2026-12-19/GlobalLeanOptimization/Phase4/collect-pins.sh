#!/usr/bin/env bash
set -eu
root=Friedland/Workstreams/RECT-H3
names='Target.lean PaperOrder126.lean ReferenceExclusionsSlim136.lean ProjectedLift.lean ProjectedTangent.lean SmallModGrid.lean CenteredCyclicNumeric.lean CenteredSeparated.lean CenteredMaskWeight.lean CenteredHistogram.lean CenteredUniformCatalog.lean CenteredNonuniformCatalog145.lean CenteredOverlayCatalog146.lean CenteredTightFinal146.lean centered.py PacketCanonical.lean OuterNearReceiverMinor54.lean SplitGeneralReceiverOpen186.lean ProjectiveFixedPairGale130.lean MotionLift133.lean CoreFanMotionRowRange294.lean CoreFanMotionGaleMax351.lean CoreFanMotionSupportRank297.lean CoreFanMotionSupportCovector549.lean ProjectiveDominantAfterRadials108.lean ProjectiveDescendedContact142.lean HigherSameRealizedCharge143.lean CoreFanPointwisePhysicalUpper566.lean CoreFanSameGramArcSections613.lean ThirdThinFamily109.lean SmallWideFastCatalog148.lean SmallDeficit87.lean'
printf 'pin\tblob\tpath\n'
for pin in d367950139538e540e52769a5f49dd9bf3ef0db7 32066b278cf308f941c30ba94b67afad085b5cc6; do
 git ls-tree -r "$pin" -- "$root" |
 awk -F '\t' -v pin="$pin" -v names="$names" '
   BEGIN{split(names,xx," ");for(i in xx)wanted[xx[i]]=1}
   {split($1,entry," ");n=split($2,parts,"/");
    if (parts[n] in wanted && $2 !~ /\/Draft\//) print pin "\t" entry[3] "\t" $2}
 '
done
