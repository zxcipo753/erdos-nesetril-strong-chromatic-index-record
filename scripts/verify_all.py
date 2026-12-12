"""Run all standalone verification modules and check AST hygiene."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

THREADS = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
           "MKL_NUM_THREADS")
for variable in THREADS:
    os.environ[variable] = "1"

MODULES = (
    ("exact_5over4", "exact_5over4/verify.py", True),
    ("induced_c5", "induced_c5/verify.py", True),
    ("exact_large_delta", "exact_large_delta/verify.py", False),
)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


ALLOWED = {
    "argparse", "ast", "collections", "fractions", "functools", "hashlib",
    "itertools", "json", "math", "operator", "os", "pathlib", "subprocess",
    "sys",
}


def audit_ast(path):
    tree = ast.parse(path.read_text(encoding="utf-8"), feature_version=(3, 9))
    asserts = 0
    floats = 0
    truediv = 0
    nonstd = 0
    for node in ast.walk(tree):
        asserts += isinstance(node, ast.Assert)
        floats += isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
        truediv += isinstance(node, ast.Div)
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED:
                    nonstd += 1
        elif isinstance(node, ast.ImportFrom):
            require(node.level == 0, "relative import")
            if node.module and node.module.split(".")[0] not in ALLOWED:
                nonstd += 1
        elif isinstance(node, ast.Name):
            if node.id in {"eval", "exec", "__import__"}:
                nonstd += 1
        elif isinstance(node, ast.Attribute):
            if node.attr in {"eval", "exec", "__import__"}:
                nonstd += 1
    counts = [asserts, floats, truediv, nonstd]
    require(counts == [0, 0, 0, 0], "AST hygiene failed")
    return counts


def parse_module_output(name, stdout_text):
    lines = [line for line in stdout_text.splitlines() if line.strip()]
    require(len(lines) >= 1, "empty module output: " + name)
    if len(lines) == 2 and lines[1] == "PASS":
        payload = json.loads(lines[0])
        payload["status"] = "PASS"
        return payload
    if len(lines) == 1:
        payload = json.loads(lines[0])
        require(payload.get("status") == "PASS", "module status not PASS: " + name)
        return payload
    require(lines[-1] == "PASS", "module final line not PASS: " + name)
    digest = hashlib.sha256(stdout_text.encode("utf-8")).hexdigest()
    summary = {"status": "PASS", "lines": len(lines), "stdout_sha256": digest}
    for line in lines:
        if line.startswith("Named rejections "):
            summary["negative_controls"] = int(line.split()[-1])
        elif line.startswith("Totals "):
            parts = [int(tok) for tok in line.split()[1:]]
            summary["fixture_totals"] = parts
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fast", "full"), default="full")
    mode = parser.parse_args().mode
    base = Path(__file__).resolve().parent
    ast_summary = {"verify_all": audit_ast(Path(__file__).resolve())}
    results = {}
    flags = ["-I", "-B", "-W", "error"]
    if sys.flags.optimize >= 2:
        flags.insert(1, "-OO")
    elif sys.flags.optimize == 1:
        flags.insert(1, "-O")
    for name, rel, uses_mode in MODULES:
        script = base.joinpath(rel)
        ast_summary[name] = audit_ast(script)
        cmd = [sys.executable, *flags, str(script)]
        if uses_mode:
            cmd.extend(["--mode", mode])
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            check=False,
        )
        require(proc.returncode == 0, "module failed: " + name + ": " + proc.stderr.strip())
        results[name] = parse_module_output(name, proc.stdout)
    print(json.dumps({"status": "PASS", "ast": ast_summary, "modules": results},
                     sort_keys=True))


if __name__ == "__main__":
    main()
