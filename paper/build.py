"""Build the paper, including its complete Lean source supplement."""

# Adapted from cetagostini/erdos-66-lean (Apache-2.0).
# Changed the archive inventory, paths and PDF build date for Problem 1122.

import hashlib
from pathlib import Path
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
SUPPLEMENT = ROOT / ".lake/paper/erdos-1122-lean.zip"


def supplement():
    # Include the paper sources too, so extracting the attachment suffices to rebuild it.
    inputs = [
        ".gitignore", ".github/workflows/palomar.yml", "README.md",
        "LICENSE", "LICENSES/README.md", "LICENSES/Apache-2.0.txt", "LICENSES/CC-BY-4.0.txt",
        "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "Challenge.lean", "Solution.lean", "Erdos1122.lean", "Check.lean", "CampaignCheck.lean",
        "comparator.json", "formalization.yaml", "paper/build.py",
        "paper/erdos-1122.typ", "paper/estimates.typ", "paper/figures.typ",
    ]
    inputs.extend(p.relative_to(ROOT).as_posix() for p in (ROOT / "Erdos1122").rglob("*.lean"))
    inputs.extend(p.relative_to(ROOT).as_posix() for p in (ROOT / "verification").glob("*.json"))
    SUPPLEMENT.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(SUPPLEMENT, "w") as archive:
        for name in sorted(inputs):
            info = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (ROOT / name).read_bytes(), compress_type=ZIP_DEFLATED)
    return hashlib.sha256(SUPPLEMENT.read_bytes()).hexdigest()


if __name__ == "__main__":
    subprocess.run([
        "typst", "compile", "--root", ".", "--ignore-system-fonts",
        "--pdf-standard", "a-3b", "--creation-timestamp", "1798761600",
        "--input", f"source-digest={supplement()}",
        "paper/erdos-1122.typ", "paper/erdos-1122.pdf",
    ], cwd=ROOT, check=True)
