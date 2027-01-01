# SPDX-License-Identifier: Apache-2.0
"""Compile, replay, remove donor declarations individually, then restore and replay.

Run from the project root under lake env after building the native imports.
Use an isolated directory so no previously compiled bridge can mask a failure.
"""

import os
from pathlib import Path
import re
import subprocess
import tempfile


MODULES = [
    "MathEconLibExamples.Choice.InterbankClearing",
    "MathEconLibExamples.Choice.AssetClearing"
]
CLIENT = "MathEconLibExamples.Choice.ExactPaymentTargets"
NAMESPACE = "MathEconLib.Examples.Choice.InterbankClearing"
DECLARATIONS = [
    "ExactTarget",
    "targetFunding",
    "exact_target_necessary",
    "exact_target_sufficient",
    "exact_target_budget_iff",
    "exact_target_outside_bound",
    "cross_asset_target_test"
]
REMOVE = "asset_injection_bound"
MEL = Path(".")


def path(module):
    return Path(*module.split("."))


def check(work, removals=None):
    env = dict(os.environ)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    if removals is None:
        removals = [(MODULES[-1], REMOVE)]
    if not removals or any(module not in MODULES for module, _ in removals):
        raise ValueError("Each removal must target a compiled module")
    client = path(CLIENT).with_suffix(".lean").read_bytes()
    if re.search(rb"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b|^\s*(axiom|constant)\s", client, re.M):
        raise RuntimeError("Unsupported declaration or proof escape")

    def compile_module(module, source, missing=None):
        target = work / path(module)
        target.parent.mkdir(parents=True, exist_ok=True)
        src = target.with_suffix(".lean")
        src.write_bytes(source)
        out = target.with_suffix(".olean")
        out.unlink(missing_ok=True)
        result = subprocess.run(
            ["lean", "-R", str(work), "-DautoImplicit=false", "-DwarningAsError=true",
             "-o", str(out), str(src)], env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(module, "exit", result.returncode, flush=True)
        if result.stdout:
            print(result.stdout, flush=True)
        if missing:
            lines = [s for s in result.stdout.splitlines() if "error" in s.lower()]
            use = next(i for i, line in enumerate(client.decode().splitlines(), 1) if missing in line)
            if (result.returncode != 1 or not lines or missing not in lines[0]
                    or f"{src.name}:{use}:" not in lines[0]
                    or not re.search("unknown|invalid field", lines[0], re.I)):
                raise RuntimeError("Expected a missing declaration at the consumer call")
        else:
            result.check_returncode()

    def replay(module, fresh=False):
        cmd = ["leanchecker"]
        if fresh:
            cmd.append("--fresh")
        else:
            cmd.append("--verbose")
        subprocess.run(cmd + [module], env=env, check=True)

    for module in MODULES:
        compile_module(module, (MEL / path(module).with_suffix(".lean")).read_bytes())
    compile_module(CLIENT, client)
    audit = work / "Audit.lean"
    names = [NAMESPACE + "." + n for n in DECLARATIONS]
    audit.write_text(f"import {CLIENT}\n" + "".join(f"#print axioms {n}\n" for n in names))
    result = subprocess.run(["lean", "-DwarningAsError=true", str(audit)], env=env,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    result.check_returncode()
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result.stdout)
    if not names or sorted(n for n, _ in rows) != sorted(names):
        raise RuntimeError("Incomplete axiom audit")
    for n, axioms in rows:
        if set(axioms.replace(",", " ").split()) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError((n, axioms))
    replay(CLIENT)

    for donor, name in removals:
        original = (MEL / path(donor).with_suffix(".lean")).read_text()
        marker = "theorem " + name + " "
        if original.count(marker) != 1:
            raise RuntimeError("Unexpected donor declaration")
        start = original.rindex("/--", 0, original.index(marker))
        stop = re.search(r"^(?:/--|end )", original[start + 3:], re.M)
        if not stop:
            raise RuntimeError("Unknown declaration boundary")
        end = start + 3 + stop.start()
        if original[start:end].count("theorem ") != 1:
            raise RuntimeError("Unexpected removal span")
        print("Removing", name, flush=True)
        compile_module(donor, (original[:start] + original[end:]).encode())
        replay(donor)
        compile_module(CLIENT, client, name)
        print("Restoring", name, flush=True)
        compile_module(donor, original.encode())
        compile_module(CLIENT, client)
        replay(donor)
    replay(CLIENT, fresh=True)
    for _, name in removals:
        print("PASS", name, "required by", CLIENT, "with", len(names), "named audits")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
