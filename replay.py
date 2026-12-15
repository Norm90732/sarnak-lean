"""Replay the exact Sarnak certificate offline. Allow 7 GB of temporary disk.

Requires Python 3.9+, zstd and an installed Lean 4.35.0 release. This checks
proof terms and the export inventory. See verify.py for the source build and
the separate comparison with the original problem statement.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
COMPRESSED = "b0b9ff148bcd608b8f571fc31834f58282310ccdb84ca514117eb8e1eb9552fe"
RAW = "4856c48c20282a68059bb4d88c6853928518ae03e1582a3b747b76b9dc4dbbe2"


def check_hash(path, size, expected):
    if path.stat().st_size != size:
        raise ValueError(f"Incorrect size for {path.name}, expected {size} bytes")
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    if digest.hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch for {path.name}")
    print(f"SHA-256 verified  {expected}  {path.name}", flush=True)


def main():
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, help="path to Sarnak.ndjson.zst")
    parser.add_argument("--kernel", action="store_true",
                        help="also run Lean's leanchecker after con-ron")
    parser.add_argument("--lean-bin", type=Path,
                        default=elan / "toolchains" / "leanprover--lean4---v4.35.0" / "bin",
                        help="installed Lean 4.35.0 bin directory (default is elan's)")
    args = parser.parse_args()
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0":
        raise ValueError("Expected the package pinned to Lean 4.35.0")
    tools = args.lean_bin.resolve()
    for tool in ["lean", "con-ron"] + (["leanchecker"] if args.kernel else []):
        if not (tools / tool).is_file():
            raise ValueError(f"Missing {tools / tool}. Set --lean-bin to the installed bin directory.")
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    env["PATH"] = str(tools) + os.pathsep + os.defpath
    env["LEAN_ABORT_ON_PANIC"] = "1"
    version = subprocess.check_output([tools / "lean", "--version"], env=env, text=True)
    if not version.startswith("Lean (version 4.35.0,"):
        raise ValueError("Expected Lean 4.35.0")
    print(version.strip(), flush=True)
    check_hash(args.certificate, 994158926, COMPRESSED)
    with tempfile.TemporaryDirectory(prefix="sarnak-") as directory:
        data = Path(directory) / "Sarnak.ndjson"
        with args.certificate.open("rb") as source, data.open("xb") as output:
            subprocess.run(["zstd", "-dc"], stdin=source, stdout=output, check=True)
        check_hash(data, 6807601218, RAW)
        subprocess.run([sys.executable, "-I", ROOT / "inspect_export.py", data], check=True)
        print("Running con-ron --verified --jobs=2", flush=True)
        subprocess.run([tools / "con-ron", "--verified", "--jobs=2", data], env=env, check=True)
        if args.kernel:
            print("Running leanchecker --from-export", flush=True)
            subprocess.run([tools / "leanchecker", "--from-export", data], env=env, check=True)
        check_hash(data, 6807601218, RAW)
    print("Proof replay passed.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Replay failed. {exc}")
