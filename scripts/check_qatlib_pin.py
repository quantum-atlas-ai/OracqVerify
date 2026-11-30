"""Check the README badge against Lake's declared, locked, and checked-out Qatlib revision."""

import json
import re
import subprocess
import tomllib
from pathlib import Path

root = Path(__file__).resolve().parents[1]
project = tomllib.loads((root / "lakefile.toml").read_text())
manifest = json.loads((root / "lake-manifest.json").read_text())
declared = next(dep for dep in project["require"] if dep["name"] == "Qatlib")
locked = next(dep for dep in manifest["packages"] if dep["name"] == "Qatlib")
revision = locked["rev"]
repository = "https://github.com/quantum-atlas-ai/qatlib"
checkout = root / manifest["packagesDir"] / locked["name"]
actual = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()

if not re.fullmatch(r"[0-9a-f]{40}", revision) or not declared["rev"] == revision == actual:
    raise SystemExit(
        f"Qatlib revision mismatch: declared {declared['rev']}, locked {revision}, checkout {actual}"
    )
if not all(url.removesuffix(".git") == repository for url in (declared["git"], locked["url"])):
    raise SystemExit("Qatlib must resolve to the public repository linked by the badge.")

badge = f"[![qatlib](https://img.shields.io/badge/qatlib-{revision[:9]}-17665b)]({repository}/commit/{revision})"
badges = [line for line in (root / "README.md").read_text().splitlines() if line.startswith("[![qatlib]")]
if badges != [badge]:
    raise SystemExit(f"Update the Qatlib badge in README.md to this line:\n{badge}")
print(f"Verified Qatlib checkout and badge: {repository}/commit/{revision}")
