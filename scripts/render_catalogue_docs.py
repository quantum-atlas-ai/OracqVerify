"""Join the executable family registry to its source and literature index."""

import csv
import json
import re
import sys
from itertools import groupby
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CIRCUITS = ROOT / "OracqVerify" / "AlgorithmCircuits"
CODE_URL = "https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits"
QATLIB_URL = "https://github.com/quantum-atlas-ai/qatlib/blob"
DOMAINS = {
    "queries": "Queries and estimation",
    "walks": "Quantum walks",
    "arithmetic": "Arithmetic and transforms",
    "preparation": "State preparation",
    "dynamics": "Hamiltonian simulation",
    "variational": "Variational algorithms",
    "spectral": "Spectral algorithms and block encodings",
    "experiments": "Measurement and sampling",
    "protocols": "Communication and error correction",
}


def render(rows):
    with (ROOT / "docs/catalogue/sources.tsv").open(encoding="utf-8") as f:
        entries = list(csv.DictReader(f, delimiter="\t"))
    sources = {entry["family"]: entry for entry in entries}
    ids = [row["id"] for row in rows]
    if len(sources) != len(entries) or len(set(ids)) != len(rows) or set(ids) != sources.keys():
        raise ValueError("The executable registry and docs/catalogue/sources.tsv must list the same unique families.")
    specs = (ROOT / "docs/catalogue/specifications.md").read_text(encoding="utf-8")
    documented = re.findall(r"^### `([a-z0-9-]+)`$", specs, re.MULTILINE)
    if sorted(documented) != sorted(ids):
        raise ValueError("Document the checked properties of each registered family exactly once.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    revision = next(dep["rev"] for dep in manifest["packages"] if dep["name"] == "Qatlib")
    qatlib = f"{QATLIB_URL}/{revision}"

    yield "# Circuit families"
    yield ""
    yield (
        f"Use any of the {len(rows)} identifiers below with `algorithm-circuits source` or "
        "`algorithm-circuits rir`. The OracqVerify column links to the executable builder. "
        "Select a family identifier to read the assertions tested on its exported circuit. "
        "The Qatlib column links to related mathematical developments where one is listed. "
        "The shared export modules for every builder are "
        + ", ".join(
            f"[`Qatlib.Concepts.CircuitExport.{name}`]({qatlib}/Qatlib/Concepts/CircuitExport/{name}.lean)"
            for name in ("Syntax", "Programs", "Json")
        )
        + ". [Generation guide](index.md) · [Circuit literature](references.md)"
    )
    for group, members in groupby(rows, key=lambda row: row["category"]):
        module = group.capitalize()
        filename = f"{module}.lean"
        source_text = (CIRCUITS / filename).read_text()
        declarations = {
            match[1]: line_number
            for line_number, line in enumerate(source_text.splitlines(), 1)
            if (match := re.match(r"^(?:private )?def (\w+)\b", line))
        }
        yield ""
        yield f"## {DOMAINS[group]}"
        yield ""
        yield f"OracqVerify module [`OracqVerify.AlgorithmCircuits.{module}`]({CODE_URL}/{filename})."
        yield ""
        yield '<div class="family-index" markdown>'
        yield ""
        yield "| Family and readout | OracqVerify builder | Related Qatlib module | Literature |"
        yield "| --- | --- | --- | --- |"
        for row in members:
            family = row["id"]
            entry = sources[family]
            builder = entry["builder"]
            line = declarations[builder]
            readable_builder = re.sub(r"(?<=[a-z])(?=[A-Z])", "<wbr>", builder)
            definition = f"[<code>{readable_builder}</code>]({CODE_URL}/{filename}#L{line})"
            relative = entry["related_qatlib_module"]
            related = "—"
            if relative:
                display = relative.replace(".", ".<wbr>")
                related = f"[<code>{display}</code>]({qatlib}/{relative.replace('.', '/')}.lean)"
            references = ", ".join(f"[{n}](references.md#ref-{n})" for n in entry["references"].split(","))
            summary = row["summary"].replace("|", "\\|")
            yield f"| [`{family}`](specifications.md#{family})<br>{summary} | {definition} | {related} | {references} |"
        yield ""
        yield "</div>"


if __name__ == "__main__":
    print("\n".join(render(json.load(sys.stdin))))
