"""Render the Markdown family reference from the JSON emitted by algorithm-circuits list."""

import json
import sys
from itertools import groupby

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
    yield "# Circuit families"
    yield ""
    yield (
        f"The catalogue contains {len(rows)} static circuit families. Use a family identifier with "
        "`algorithm-circuits source` or `algorithm-circuits rir`. The site search accepts both "
        "identifiers and words from the descriptions. [Generation guide](index.md)"
    )
    for group, members in groupby(rows, key=lambda row: row["category"]):
        yield ""
        yield f"## {DOMAINS[group]}"
        yield ""
        yield "| Family identifier | Circuit and readout |"
        yield "| --- | --- |"
        for row in members:
            summary = row["summary"].replace("|", "\\|")
            yield f"| `{row['id']}` | {summary} |"


if __name__ == "__main__":
    print("\n".join(render(json.load(sys.stdin))))
