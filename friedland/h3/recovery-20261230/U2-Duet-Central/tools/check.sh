#!/bin/bash
# 厳格コンパイルと独立検査（lean/ で実行）。Mathlib は lake-manifest.json の固定版。
set -u
S="-j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000"
mkdir -p .lake/build/lib/lean/DuetU2 records
for M in Degeneration Interpolation Generic Lemma85First Factorization LeadingDegree Strip Orbit StripDet GoodBeta ShiftBasis Interp828 DivDiff828 StripCarry SpanLimit Combin85 Large85A Large85B Lemma85Large Annihilator Local72 Sys72 Count72 Main72 Eta72 Basis72 Conc72 Eigen72 EigenConc72 Coloring72 SmallB SmallPos SmallA SmallC SmallD SmallCore Reindex72 Arith85S Lemma85Small Lemma85 TangentLimit Lemma733 Lemma733Q GroupLimit Receiver ReceiverYZ GenericReceiver Rado ABound Fill JBound ReceiverQuot GenericReceiver2 IntBasis IntBasisPoint GroupMatrix IntBasisZ IntBasisVec GroupEmbed GroupEmbed2 Fam85 Fam85P; do
  lake env lean $S -o .lake/build/lib/lean/DuetU2/$M.olean -i .lake/build/lib/lean/DuetU2/$M.ilean DuetU2/$M.lean > records/$M.compile.log 2>&1; echo "$M compile rc=$?"
done
lake env lean $S DuetU2/Verify.lean > records/Verify.log 2>&1; echo "Verify rc=$?"
for M in DuetU2.Degeneration DuetU2.Interpolation DuetU2.Generic DuetU2.Lemma85First DuetU2.Factorization DuetU2.LeadingDegree DuetU2.Strip DuetU2.Orbit DuetU2.StripDet DuetU2.GoodBeta DuetU2.ShiftBasis DuetU2.Interp828 DuetU2.DivDiff828 DuetU2.StripCarry DuetU2.SpanLimit DuetU2.Combin85 DuetU2.Large85A DuetU2.Large85B DuetU2.Lemma85Large DuetU2.Annihilator DuetU2.Local72 DuetU2.Sys72 DuetU2.Count72 DuetU2.Main72 DuetU2.Eta72 DuetU2.Basis72 DuetU2.Conc72 DuetU2.Eigen72 DuetU2.EigenConc72 DuetU2.Coloring72 DuetU2.SmallB DuetU2.SmallPos DuetU2.SmallA DuetU2.SmallC DuetU2.SmallD DuetU2.SmallCore DuetU2.Reindex72 DuetU2.Arith85S DuetU2.Lemma85Small DuetU2.Lemma85 DuetU2.TangentLimit DuetU2.Lemma733 DuetU2.Lemma733Q DuetU2.GroupLimit DuetU2.Receiver DuetU2.ReceiverYZ DuetU2.GenericReceiver DuetU2.Rado DuetU2.ABound DuetU2.Fill DuetU2.JBound DuetU2.ReceiverQuot DuetU2.GenericReceiver2 DuetU2.IntBasis DuetU2.IntBasisPoint DuetU2.GroupMatrix DuetU2.IntBasisZ DuetU2.IntBasisVec DuetU2.GroupEmbed DuetU2.GroupEmbed2 DuetU2.Fam85 DuetU2.Fam85P; do
  lake env leanchecker -v $M > records/$M.kernel.log 2>&1; echo "$M leanchecker rc=$?"
  grep -E 'error|sorryAx|warning|ofReduce|trustCompiler' records/$M.kernel.log && echo "NG $M" || echo "clean $M"
done
