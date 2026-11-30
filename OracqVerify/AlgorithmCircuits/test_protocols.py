"""Compatibility entry point for tests.catalogue.protocols."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.catalogue.protocols import main

if __name__ == "__main__":
    main()
