#!/usr/bin/env python3
"""Fetch and verify only the Git commits pinned in both Lake manifests."""

import argparse
import concurrent.futures
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
PAPER_I = "7e68dcda685b774c8b26d635eadc74e3e00c1a47"


def output(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True).strip()


def verify_package(directory, spec, fetch):
    if not directory.exists() and fetch:
        directory.mkdir(parents=True)
        for args in (
            ("init", "--quiet"),
            ("remote", "add", "origin", spec["url"]),
            ("fetch", "--quiet", "--depth=1", "origin", spec["rev"]),
            ("checkout", "--quiet", "--detach", spec["rev"]),
        ):
            subprocess.run(["git", "-C", directory, *args], check=True)
    if not (directory / ".git").exists():
        raise SystemExit(f"Dependency checkout missing at {directory}")
    head = output(directory, "rev-parse", "HEAD")
    if head != spec["rev"] or output(directory, "remote", "get-url", "origin") != spec["url"]:
        raise SystemExit(f"{spec['name']}: unexpected checkout or origin at {head}")
    dirty = output(directory, "status", "--porcelain", "--untracked-files=all")
    if dirty:
        raise SystemExit(f"{spec['name']}: modified dependency files:\n{dirty}")
    return f"{spec['name']} {head}"


def project_pins(name):
    project = ROOT / name
    if (project / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit(f"{name}: toolchain pin changed")
    manifest = json.loads((project / "lake-manifest.json").read_text())
    return project / manifest["packagesDir"], {
        spec["name"]: spec for spec in manifest["packages"]
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="populate missing pinned checkouts")
    args = parser.parse_args()
    borel_path, borel = project_pins("borel-renewal")
    arithmetic_path, arithmetic = project_pins("ca-contact-frequency")
    baseline = arithmetic.pop("ca_all_ties_followup")
    if baseline["rev"] != PAPER_I or baseline["url"] != "https://github.com/LouisMlt/ca-contact-jumps":
        raise SystemExit("Arithmetic project no longer pins the audited Paper I revision")
    if borel["mathlib"]["rev"] != MATHLIB or {
        name: (spec["url"], spec["rev"]) for name, spec in borel.items()
    } != {
        name: (spec["url"], spec["rev"]) for name, spec in arithmetic.items()
    }:
        raise SystemExit("Both projects must pin the same audited Mathlib and transitive revisions")

    if args.fetch and not arithmetic_path.exists():
        borel_path.mkdir(parents=True, exist_ok=True)
        arithmetic_path.parent.mkdir(parents=True, exist_ok=True)
        arithmetic_path.symlink_to(borel_path, target_is_directory=True)
    paths = [(borel_path / name, spec) for name, spec in borel.items()]
    if borel_path.resolve() != arithmetic_path.resolve():
        paths.extend((arithmetic_path / name, spec) for name, spec in arithmetic.items())
    paths.append((arithmetic_path / baseline["name"], baseline))
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for report in pool.map(lambda entry: verify_package(*entry, args.fetch), paths):
            print(f"Verified {report}", flush=True)


if __name__ == "__main__":
    main()
