"""Smoke test for oblivious-ocrs."""
from __future__ import annotations

import oblivious_ocrs


def test_package_version() -> None:
    assert oblivious_ocrs.__version__ == "1.0.1"
