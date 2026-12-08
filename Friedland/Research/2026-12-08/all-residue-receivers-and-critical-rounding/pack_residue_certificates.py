"""Package retained raw JSON evidence outside Git in two reproducible formats."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile
import zipfile


FOLDERS = (
    "residue_receiver_continuation/anchor4_results",
    "residue_receiver_continuation/anchor_residue_results",
    "residue_receiver_continuation/anchor_residue_repairs",
    "residue_pooling_continuation/results",
    "residue_pooling_continuation/growth_results",
    "residue_pooling_continuation/growth_repairs",
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root, out = args.source_root.resolve(), args.out.resolve()
    if out.exists() and any(out.iterdir()):
        raise SystemExit("output must be new or empty")
    if any((p / ".git").exists() for p in (out, *out.parents)):
        raise SystemExit("raw evidence output must be outside a Git checkout")
    out.mkdir(parents=True, exist_ok=True)
    payload = {}
    for folder in FOLDERS:
        for source in sorted((root / folder).glob("*.json")):
            if source.name == "VERIFICATION.json":
                continue
            payload[str(source.relative_to(root))] = source.read_bytes()
    accepted = {}
    anchor = json.loads((root / "residue_receiver_continuation/ANCHOR_CERTIFICATE_INDEX.json").read_text())
    for rec in anchor["selected"]:
        accepted["residue_receiver_continuation/" + rec["path"]] = rec["sha256"]
    growth = json.loads((root / "residue_pooling_continuation/GROWTH_ACCEPTED_INDEX.json").read_text())
    for case in growth["accepted_configurations"]:
        for rec in case["records"]:
            accepted["residue_pooling_continuation/" + rec["path"]] = rec["sha256"]
    for name, data in payload.items():
        if name.startswith("residue_pooling_continuation/results/"):
            accepted[name] = digest(data)
    assert len(accepted) == 136
    assert all(digest(payload[name]) == sha for name, sha in accepted.items())
    manifest = {
        "scope": "Raw actual-factor records; accepted indices distinguish main inputs from retained initial failures and exploratory controls.",
        "repository": "miracleyacchi-lab/open-math-research",
        "proof_package": "Friedland/Research/2026-12-08/all-residue-receivers-and-critical-rounding",
        "accepted_prime_certificates": len(accepted),
        "records": [
            {"path": name, "bytes": len(data), "sha256": digest(data),
             "main_theorem_accepted": name in accepted}
            for name, data in sorted(payload.items())
        ],
    }
    manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode()
    payload["RAW_CERTIFICATE_MANIFEST.json"] = manifest_bytes
    stem = "friedland-residue-certificates-20261208"
    zip_path = out / (stem + ".zip")
    with zipfile.ZipFile(zip_path, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(payload.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 12, 8, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    tar_path = out / (stem + "-mirror.tar.gz")
    with tar_path.open("xb") as file:
        with gzip.GzipFile(filename="", mode="wb", fileobj=file, mtime=0, compresslevel=9) as zipped:
            with tarfile.open(fileobj=zipped, mode="w", format=tarfile.USTAR_FORMAT) as archive:
                for name, data in sorted(payload.items()):
                    info = tarfile.TarInfo(name)
                    info.size, info.mode, info.mtime = len(data), 0o644, 0
                    archive.addfile(info, io.BytesIO(data))
    with zipfile.ZipFile(zip_path) as archive:
        assert set(archive.namelist()) == set(payload)
        assert all(archive.read(name) == data for name, data in payload.items())
    with tarfile.open(tar_path, "r:gz") as archive:
        assert set(archive.getnames()) == set(payload)
        assert all(archive.extractfile(name).read() == data for name, data in payload.items())
    receipt = {
        "status": "LOCAL_ARCHIVE_READBACK_PASS",
        "raw_records": len(payload) - 1,
        "accepted_prime_certificates": len(accepted),
        "manifest_sha256": digest(manifest_bytes),
        "archives": [
            {"file": p.name, "bytes": p.stat().st_size, "sha256": digest(p.read_bytes())}
            for p in (zip_path, tar_path)
        ],
        "durable_remote_readback": "pending",
    }
    (out / "RAW_CERTIFICATE_MANIFEST.json").write_bytes(manifest_bytes)
    (out / "LOCAL_ARCHIVE_RECEIPT.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()
