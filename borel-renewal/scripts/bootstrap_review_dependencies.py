#!/usr/bin/env python3
"""Fetch the Git dependency commits from the pinned Lake manifest."""

import json
from pathlib import Path
import subprocess


def git(directory, *args):
    subprocess.run(["git", "-C", str(directory), *args], check=True)


def main():
    root = Path(__file__).resolve().parent.parent
    manifest = json.loads((root / "lake-manifest.json").read_text())
    packages = root / manifest["packagesDir"]
    for package in manifest["packages"]:
        path = packages / package["name"]
        revision = package["rev"]
        if not path.exists():
            path.mkdir(parents=True)
            git(path, "init", "--quiet")
            git(path, "remote", "add", "origin", package["url"])
            git(path, "fetch", "--depth=1", "origin", revision)
            git(path, "checkout", "--detach", revision)
        head = subprocess.check_output(
            ["git", "-C", str(path), "rev-parse", "HEAD"], text=True
        ).strip()
        if head != revision:
            raise SystemExit(f"{path}: expected {revision}, got {head}")
        print(f"{package['name']} {head}", flush=True)


if __name__ == "__main__":
    main()
