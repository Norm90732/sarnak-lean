"""Check the root Lake build against the original problem in an isolated directory."""
import os
from pathlib import Path
import shutil
import tempfile
import verify


def main():
    verify.logs.mkdir(parents=True, exist_ok=True)
    verify.check_sources()
    project = verify.root
    source = verify.proof
    path = verify.capture(["lake", "env", "printenv", "LEAN_PATH"], project)
    if not (project / ".lake/build/lib/lean/Sarnak.olean").is_file():
        raise SystemExit("Run lake build Sarnak:static first.")
    args = ["lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true"]
    log = verify.run("lake-audit", args + ["Audit.lean"], source, {"LEAN_PATH": path})
    verify.check_axioms(log, verify.results)
    with tempfile.TemporaryDirectory(dir=verify.build) as folder:
        test = Path(folder)
        shutil.copyfile(project / "lean-toolchain", test / "lean-toolchain")
        mod = Path("OMAStatements/S_wp_sarnak_conjecture")
        (test / mod.parent).mkdir()
        shutil.copyfile(source / "originals/S_wp_sarnak_conjecture.lean.txt",
                        test / mod.with_suffix(".lean"))
        env = {"LEAN_PATH": str(test) + os.pathsep + path}
        verify.run("lake-statement", ["lean", "-o", mod.with_suffix(".olean"),
                                      mod.with_suffix(".lean")], test, env)
        wrapper = (project / "review/wp-sarnak-conjecture.lean.txt").read_text()
        (test / "Compare.lean").write_text(wrapper + "\n#print axioms OMA.solution\n")
        log = verify.run("lake-comparison", args + ["Compare.lean"], test, env)
        verify.check_axioms(log, ["OMA.solution"])
    verify.note("The library matches the original Left to Solve target.")


if __name__ == "__main__":
    main()
