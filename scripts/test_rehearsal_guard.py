#!/usr/bin/env python3
"""Negative binding/metadata cases for the pinned rehearsal guard."""

import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--pipeline", type=Path, required=True)
    args = p.parse_args()
    spec = importlib.util.spec_from_file_location("guard", Path(__file__).with_name("rehearsal_guard.py"))
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    contract, _ = guard.contracts(args.pipeline)
    source = Path(__file__).resolve().parents[1]
    options = {"authorization_relationship": "I am a responsible author or maintainer",
        "comparator_config_path": "comparator.json", "formalization_metadata_path": "formalization.yaml"}

    class Cases(unittest.TestCase):
        def test_valid_request(self):
            guard.validate_request(contract, "shaikidris/kkp-asymptotic-spectral-bound",
                "a" * 40, "a1b2c3d4e5f6", options)

        def test_bad_request_id(self):
            with self.assertRaises(Exception):
                guard.validate_request(contract, "shaikidris/kkp-asymptotic-spectral-bound",
                    "a" * 40, "too-long-request-id", options)

        def test_missing_authorization(self):
            with self.assertRaises(Exception):
                guard.validate_request(contract, "shaikidris/kkp-asymptotic-spectral-bound",
                    "a" * 40, "a1b2c3d4e5f6", {k: v for k, v in options.items()
                        if k != "authorization_relationship"})

        def test_embedded_orcid(self):
            import yaml
            metadata = yaml.safe_load((source / "formalization.yaml").read_text())
            metadata["project"]["authors"] = ["Idris Ali Shaik (0000-0002-1825-0097)"]
            with tempfile.TemporaryDirectory() as d:
                f = Path(d) / "formalization.yaml"
                f.write_text(yaml.safe_dump(metadata))
                with self.assertRaises(Exception):
                    guard.validate_metadata(contract, f)

        def test_dirty_and_mismatched_checkout(self):
            with tempfile.TemporaryDirectory() as d:
                root = Path(d)
                subprocess.run(["git", "init", "-q", str(root)], check=True)
                (root / "file").write_text("original")
                subprocess.run(["git", "-C", d, "add", "file"], check=True)
                subprocess.run(["git", "-C", d, "-c", "user.name=Guard Test", "-c",
                    "user.email=guard@example.invalid", "commit", "-qm", "fixture"], check=True)
                sha = guard.git(root, "rev-parse", "HEAD")
                guard.exact_checkout(root, sha)
                with self.assertRaises(Exception):
                    guard.exact_checkout(root, "0" * 40)
                (root / "file").write_text("dirty")
                with self.assertRaises(Exception):
                    guard.exact_checkout(root, sha)

        def test_pipeline_mismatch(self):
            with self.assertRaises(Exception):
                guard.exact_checkout(args.pipeline, "0" * 40)

    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Cases))
    return not result.wasSuccessful()


if __name__ == "__main__":
    raise SystemExit(main())
