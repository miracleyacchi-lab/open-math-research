from pathlib import Path
import csv,sys
n=sys.argv[1]
d=Path("h3-publish-1522/G29")
src=d/f"PHYSICAL-PREFIXES-{n}.tsv"
rows=list(csv.DictReader(src.open(),delimiter='\t'))
out=["bank\tn\t2n\tphysical_Pade_prefix\tremaining_observations\t32_windows_by_bank\texact_det\tnew_shared_holes_local_exit\tother_phys_evidence"]
for r in rows:
    phys="phys row0 and row1 readback; only row0 cols0–7 AX simple check (see G29Physical)" if r["bank"]=="670" else ""
    out.append("\t".join(r[k] for k in ("bank","n","2n","physical_prefix_credited","open_observations_under_old_route","ceil32_if_startable"))+"\topen\topen\t"+phys)
(d/"DETERMINANT-LEDGER.tsv").write_text("\n".join(out)+"\n")
print(sum(int(r['open_observations_under_old_route']) for r in rows),sum(int(r['ceil32_if_startable']) for r in rows))
