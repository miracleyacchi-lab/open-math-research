#!/usr/bin/env bash
set -eu
B=$1; R=$B/h3-durable-restart; D=$B/h3-next-physical/FIRSTAXES; O=$B/h3-band-rehydrate/obj
for spec in "SixOneSourceOmittedPacketRow sourceOnly_omitted_packet_row SixOneActualD1SourceOnlyRawMatrix" "SixOneSourcePacketRank sourceOnly_packet_rank_of_Cauchy_rows SixOneSourceOnlyRawMinor SixOneD1ClusterMinor" "SixOneSourceCompleteLiteralPacket sourceOnly_complete_literal_packet SixOneSourceOmittedPacketRow SixOneSourcePacketRank SixOneActualSourceRankFromPacket SixOneActualSourcePacketRate" "SixOneActualASourceRank actualD1A_source_rank SixOneSourceCompleteLiteralPacket SixOneActualACommonCauchy" "SixOneActualBSourceRank actualD1B_source_rank_all_packets SixOneActualASourceRank SixOneActualBCommonLinear" "SixOneSourceChooseLiteralMinor sourceOnly_choose_literal_minor"; do
 read -ra f <<<"$spec"; m=${f[0]}; args=(); for dep in "${f[@]:2}"; do args+=(--input "$O/$dep.olean"); done
 while [ ! -s "$D/$m.lean" ]; do sleep 2; done
 python3 "$R/replay_unit.py" --project "$PWD" --source "$D/$m.lean" --objects "$O" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-actual-omitted-packet.sh" --position "FIRSTAXES:actual-A-B-rank:$m" --decl "RectangularH3.FirstAxes.SixOne.${f[1]}" "${args[@]}" > "$D/$m.native.log" 2>&1
done
