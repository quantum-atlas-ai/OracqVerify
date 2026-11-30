"""Compatibility entry point for tests.catalogue.test_catalogue."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.catalogue.test_catalogue import main, test_static_catalogue

__all__ = ["main", "test_static_catalogue"]


if __name__ == "__main__":
    main()
