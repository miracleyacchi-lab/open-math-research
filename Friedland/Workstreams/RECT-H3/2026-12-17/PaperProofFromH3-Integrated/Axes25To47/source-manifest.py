"""Record/verify the precise source blobs used in this packet (read-only)."""
from hashlib import sha256
import subprocess
import sys
repo = sys.argv[1] if len(sys.argv)>1 else "/tmp/h3-wave101/repo"
base = "Friedland/Workstreams/RECT-H3"
root = "406860f29b06ae98dba887dbedf753496ea0803d"
audit = "27e4edff294658a3bf61af1cb7d04686439c14aa"
middle = "fc29f194675232a073a87817aef5ecbf99bffc40"
hall = "58927f725f961e631b70391e5c009c50cb93fe14"
outer = "b505b83240697dd4a9fd9153709471ad18f56122"
old = "770ee67351d44ac9d36489d8f7579c205863e9e1"
stationary = "d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69"
docs = [
    (root,"2026-12-16/complete-rectangular-h3", "PROOF.md DEPENDENCIES.md"),
    (audit,"2026-12-17/PaperProofFromH3-LargeAxis/Main", "PROOF.ja.md"),
    (middle,"2026-12-16/all-first-axes-from-25",
     "PROOF.md BRAID.md BRAID_WINDOW.md PROJECTIVE_COVER.md PROJECTIVE_RECORD.md UPPER47.md CONCENTRATION.md INTEGER_CONTACT.md CROSS_COST.md CROSS_LIFTS.md"),
    (hall,"2026-12-16/fortyeight-and-hall-windows","HALL_WINDOW.md NARROW_WINDOW.md CENTERED.md FORTYEIGHT.md"),
    (outer,"2026-12-16/seven-eight-closure","LINEAR_MIXED.md MIXED_GROWTH.md linear_mixed.py linear_mixed.log"),
    (old,"2026-12-16/fixed-axis-and-finite-exception-reduction","OLD_CODE_GROWTH.md"),
    (old,"2026-12-16/five-rows-and-third-width","TORUS.md TORUS_HIGH.md"),
    (old,"2026-12-16/half-billion-and-middle-strips","FOLDED_CROSSES.md"),
    (stationary,"2026-12-16/affine-fiber-and-split-global-ranks","STATIONARY_FOURIER.md"),
    (audit,"2026-12-17/PaperProofFromH3/StationaryGeometry","GEOMETRY.md"),
    (audit,"2026-12-17/PaperProofFromH3-Projective/Projective","FOURIER-FORMATTED.ja.md PROJECTIVE-GLUING.ja.md PROJECTIVE-COVER-AUDIT.ja.md"),
    (audit,"2026-12-17/PaperProofFromH3-LargeAxis/MiddleAxes","BRAID-COMMON.ja.md UPPER47-COMMON.ja.md REPLAY_STATUS.txt"),
    (audit,"2026-12-17/PaperProofFromH3-RankContradiction/Width","ALLOCATION.md WIDTH_GEOMETRY.md"),
    (audit,"2026-12-17/PaperProofFromH3-RankContradiction/ContactFlag","PROJECTIVE-CONCLUSION.ja.md CONTACT-TELESCOPE.ja.md"),
    (audit,"2026-12-17/PaperProofFromH3-RankContradiction/Centered","PROOF.md"),
    (audit,"2026-12-17/PaperProofFromH3-FoldedAndUnsplit/Main","FOLDED-CRITERION.ja.md"),
]
for commit, directory, filenames in docs:
    for filename in filenames.split():
        path = f"{base}/{directory}/{filename}"
        content = subprocess.check_output(["git", "-C", repo,"show",f"{commit}:{path}"])
        print(sha256(content).hexdigest(), commit, path)
