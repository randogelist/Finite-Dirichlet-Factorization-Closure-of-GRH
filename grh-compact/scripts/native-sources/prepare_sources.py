"""Populate the pinned analytic import closure in a native overlay's source directory."""

import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request


REPOSITORY = "https://github.com/homeowmorphism/riemann-hypothesis-original"
COMMIT = "cfabf56cd40776cf3f46d6d462f1c5e09dcfe607"


def fetch_file(path, checkout):
    if checkout is not None:
        return subprocess.check_output(["git", "-C", str(checkout), "show", f"{COMMIT}:{path}"])
    url = f"https://raw.githubusercontent.com/homeowmorphism/riemann-hypothesis-original/{COMMIT}/{path}"
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url, timeout=30) as response:
                return response.read()
        except (TimeoutError, urllib.error.URLError):
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def read_source(record, checkout, project):
    path = record["path"]
    if not re.fullmatch(r"src/Formalism/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean", path):
        raise ValueError(f"Invalid import path {path}")
    destination = project.joinpath(*PurePosixPath(path).parts)
    if destination.resolve() != destination:
        raise ValueError(f"Redirected source path {destination}")
    exists = destination.exists()
    data = destination.read_bytes() if exists else fetch_file(path, checkout)
    git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if git_blob != record["git_blob"] or hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise ValueError(f"Source digest mismatch for {path}")
    return destination, data, exists


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Project root containing the src directory")
    parser.add_argument("--checkout", type=Path, help="Read Git objects from an existing original checkout")
    args = parser.parse_args()
    project = args.project.resolve(strict=True)
    manifest = json.loads(Path(__file__).with_name("formalism-sources.json").read_text(encoding="utf-8"))
    records = manifest["files"]
    if manifest["repository"] != REPOSITORY or manifest["commit"] != COMMIT:
        raise ValueError("Unexpected source pin")
    if len(records) != 59 or len({r["path"] for r in records}) != len(records):
        raise ValueError("Invalid analytic import closure")
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        batch = list(pool.map(lambda r: read_source(r, args.checkout, project), records))
    for destination, data, exists in batch:
        if exists:
            continue
        destination.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=destination.parent, delete=False) as tmp:
            tmp.write(data)
            temporary = Path(tmp.name)
        try:
            temporary.replace(destination)
        finally:
            temporary.unlink(missing_ok=True)
    print(f"Verified {len(batch)} analytic source files at {COMMIT}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
