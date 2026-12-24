#!/usr/bin/env python3
"""Check the public sources, build once with Lake, and audit all declarations."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
AX = ["propext", "Classical.choice", "Quot.sound"]
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
MATHLIB_LOCK = "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5"
PERSON = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")

TARGETS = [
    "Pinch.regular_weight",
    "Pinch.optical_bands",
    "Pinch.relative_bands",
    "Pinch.band_limit",
    "Pinch.weak_scaling",
    "Pinch.pulse_response",
    "Pinch.pulse_cutoff",
    "Pinch.logarithmic",
    "Pinch.lower_upper",
    "Pinch.strong_log",
    "Pinch.atomic_gaps",
    "Pinch.atomic_limit",
    "Pinch.unbounded_error",
    "Pinch.pulse_variance",
    "Pinch.thermodynamic_covariance",
    "Pinch.anticorrelation",
    "Pinch.first_moment",
    "Pinch.inverse_square_tail",
    "Pinch.inverse_square_limit",
    "Pinch.spectral_rules",
    "Pinch.commutator",
    "Pinch.elastic_counterexample",
    "Pinch.finite_momentum",
    "Pinch.density_pinch",
    "Pinch.static_pinch",
    "Pinch.probe_pinch",
    "Pinch.cone_to_disk",
    "Pinch.box_ward",
    "Pinch.local_sum_rule",
    "Pinch.bulk_sum_rule",
    "Pinch.current_representation",
    "Pinch.dynamic_exponent",
    "Pinch.coexistence_tails",
    "Pinch.charge_concentration",
    "Pinch.additive_plateau",
    "Pinch.bm4_limits",
    "Pinch.zero_frequency_atom",
    "Pinch.optical_collapse",
    "Pinch.ground_basis",
    "Pinch.matrix_commutator",
    "Pinch.finite_propagation",
    "Pinch.operator_disk",
    "Pinch.lehmann_transform",
    "Pinch.peierls_response",
    "Pinch.closed_system",
    "Pinch.master_pinch",
    "Pinch.peierls_paths",
    "Pinch.worldline_pinch",
    "Pinch.uniform_mixing",
    "Pinch.full_circle",
    "Pinch.susceptibility_scale",
    "Pinch.square_to_closed",
    "Pinch.square_pinch",
    "Pinch.realize_response",
    "Pinch.integrable_envelopes",
    "Pinch.square_concentration",
    "Pinch.square_paths",
    "Pinch.density_sufficient",
    "Pinch.optical_laplace",
    "Pinch.optical_dilations",
    "Pinch.single_ratio_counterexample",
    "Pinch.square_upper",
    "Pinch.momentum_no_log",
    "Pinch.density_filter",
    "Pinch.moving_weak",
    "Pinch.density_ratio_bounds",
    "Pinch.density_optical_comparison",
    "Pinch.density_ratio_limit",
    "Pinch.two_time_ratios",
    "Pinch.two_three_criterion",
    "Pinch.density_derivative",
    "Pinch.density_rate_test",
    "Pinch.adjacent_bounds",
    "Pinch.adjacent_limit",
    "Pinch.dynamic_band",
    "Pinch.hard_window_limit",
    "Pinch.hard_no_log",
    "Pinch.susceptibility_no_log",
    "Pinch.commutator_no_log",
    "Pinch.integrated_weight",
    "Pinch.integrated_weight_limit",
    "Pinch.sampled_ratios",
]
CHECKS = [
    Path("Axioms.lean"),
    Path("scripts/Interface.lean"),
    Path("scripts/Downstream.lean"),
]
SUPPORT = list(map(Path, (
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff",
    "LICENSE",
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "formalization.yaml",
    "comparator.json",
    "scripts/check.py",
    "scripts/verify.sh",
    "scripts/compare.sh",
)))
BAN = re.compile(
    r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
    r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|"
    r"partial\s+def|set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b"
)
COMPILED = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}
PINNED = {
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "lakefile.toml": "2bded2cabad71183309632d1706e29e454377de0996bb113b9da1abd0b50aade",
    "lake-manifest.json": "203ad6e1328e89190a9a84b095acd3bd6e010d84c5290a4b30ab9f8c247cc273",
}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(files):
    return "".join(
        f"{digest(p.read_bytes())}  {p.as_posix()}\n"
        for p in sorted(files, key=lambda p: p.as_posix())
    )


def load(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"Duplicate JSON key in {path}")
        return obj
    return json.loads(read(path), object_pairs_hook=unique)


def metadata():
    cfg = load("comparator.json")
    require(
        cfg == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=TARGETS,
            permitted_axioms=AX,
        ),
        "Unexpected comparator configuration",
    )
    meta = load("formalization.yaml")  # JSON subset of YAML; no external parser required
    project = meta["project"]
    require(
        meta["version"] == "v0.4"
        and project["license"] == "Apache-2.0"
        and project["authors"] == [PERSON]
        and project["responsible_maintainers"] == [PERSON["name"]]
        and 0 < len(project["name"]) <= 300
        and 0 < len(project["description"]) <= 10000,
        "Unexpected project metadata",
    )
    digits = PERSON["orcid"].replace("-", "")
    v = 0
    for ch in digits[:-1]:
        v = 2 * (v + int(ch)) % 11
    require((v + int(digits[-1])) % 11 == 1, "Invalid ORCID check digit")
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    proof, *references = meta["sources"]
    require(
        proof["title"] == project["name"]
        and proof["authors"] == [PERSON]
        and proof["type"] == "original-proof"
        and proof["relationship"] == "other"
        and proof.get("note"),
        "Unexpected proof provenance",
    )
    require(
        len(references) >= 4
        and all(
            ref["relationship"] == "background"
            and ref["type"] == "paper"
            and ref["title"]
            and ref["location"]
            and ref["authors"]
            and all(isinstance(a, str) and a.strip() for a in ref["authors"])
            for ref in references
        ),
        "Unexpected background references",
    )
    methods = meta["automation"]["methods"]
    require(
        meta["classification"] == dict(
            arxiv=["math-ph", "cond-mat.stat-mech"],
            msc2020=["82B10", "82B20"],
        )
        and len(methods) == 1
        and methods[0].get("method") == "agent"
        and methods[0].get("framework") == "OpenAI Codex"
        and methods[0].get("tool_setup")
        and methods[0].get("prompting_notes")
        and meta["review"]["status"] == "self-assessed"
        and meta["fidelity"]["divergences"],
        "Unexpected classification, automation, or review metadata",
    )
    related = meta["related_formalizations"]
    require(
        isinstance(related, list)
        and len(related) >= 1
        and all(
            isinstance(item, dict)
            and isinstance(item.get("id"), str)
            and item["id"].startswith("https://")
            and isinstance(item.get("relationship"), str)
            and item["relationship"].strip()
            for item in related
        ),
        "Unexpected related_formalizations metadata",
    )
    status = meta["status"]
    require(
        meta["alignment"] == {"targets": TARGETS}
        and status["sorry_count"] == status["sorry_in_definitions"] == 0
        and status["axioms"] == AX
        and status["main_results"] == [
            dict(
                declaration=decl,
                file="Solution.lean",
                sorry_count=0,
                axioms=AX,
                comparator_config="comparator.json",
                literature_dependencies=[],
            )
            for decl in TARGETS
        ],
        "Result metadata does not match the public interface",
    )
    cff = read("CITATION.cff")
    require(
        f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
        and 'affiliation: "Sakana AI"' in cff
        and 'repository-code: "https://github.com/takkyu2/master-pinch-lean"' in cff
        and "license: Apache-2.0" in cff
        and f'https://orcid.org/{PERSON["orcid"]}' in cff,
        "Citation metadata mismatch",
    )
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    for name, expected in PINNED.items():
        require(digest(Path(name).read_bytes()) == expected, f"Unexpected {name}")


def release_files():
    for folder, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git", "__pycache__"))
        for d in dirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(names):
            if name in (".git", ".DS_Store"):
                continue
            p = Path(folder, name)
            require(
                p.is_file() and not p.is_symlink() and p.suffix not in COMPILED,
                f"Unexpected file type at {p}",
            )
            require(
                not p.read_bytes().startswith(b"version https://git-lfs.github.com/spec/v1"),
                f"LFS pointer at {p}",
            )
            yield p


def statements():
    spec = read("Challenge.lean")
    defs = read("Pinch/Defs.lean")
    ch_defs = spec.split("@[expose] public section\n", 1)[1].split("\ntheorem regular_weight ", 1)[0]
    pd_defs = defs.split("@[expose] public section\n", 1)[1].removesuffix("\nend Pinch\n")
    require(ch_defs == pd_defs, "Challenge.lean definitions differ from Pinch/Defs.lean")
    model_decls = re.findall(r"^(?:def|abbrev) (\w+)", pd_defs, re.M)
    covered = read("scripts/Interface.lean").split("let model : Array Name := #[", 1)[1].split("]", 1)[0]
    require(
        len(model_decls) == 110 and model_decls == re.findall(r"\x60Pinch\.(\w+)", covered),
        "Interface.lean model list does not match Pinch/Defs.lean",
    )
    sorry_blocks = [
        m.group(1)
        for m in re.finditer(r"^theorem (\w+)[^\n]*(?:\n(?!theorem ).*)*", spec, re.M)
        if re.search(r":= by sorry$", m.group(0), re.M)
    ]
    short_names = [name.split(".")[-1] for name in TARGETS]
    require(
        len(sorry_blocks) == len(TARGETS) == spec.count("sorry"),
        "Unexpected statement placeholder count in Challenge.lean",
    )
    require(sorry_blocks == short_names, "Challenge theorem inventory mismatch")
    solution = read("Solution.lean")
    sol_names = re.findall(r"^theorem (\w+)\b", solution, re.M)
    require(sol_names == short_names, "Solution theorem inventory mismatch")
    for m in re.finditer(r"^(theorem \w+[\s\S]*?) := by sorry$", spec, re.M):
        sig = m.group(1)
        require(solution.count(sig + " :=") == 1, f"Signature mismatch in Solution.lean: {sig[:60]}")
    require(
        re.findall(r"^#print axioms (\S+)$", read(CHECKS[0]), re.M) == TARGETS,
        "Axioms.lean is not synchronized with comparator.json",
    )
    return re.sub(r":= by sorry$", ":= by", spec, flags=re.M)


def restate():
    """Re-elaborate all 110 definitions and 82 theorem types in a fresh namespace and prove via Solution."""
    ch = read("Challenge.lean")
    part, declarations = ch.split("\ntheorem ", 1)
    part = part.split("namespace Pinch\n", 1)[1].strip()
    seen = []

    def rename_def(match):
        keyword, name = match.groups()
        seen.append(name)
        return f"{keyword} {name}"

    part = re.sub(r"^(def|abbrev) (\w+)", rename_def, part, flags=re.M)
    lines = [
        "module",
        "public import Solution",
        "",
        "@[expose] public section",
        "noncomputable section",
        "open Filter Topology MeasureTheory Set Real",
        "namespace Restated",
        "",
        part,
        "",
    ]
    for name in seen:
        lines.append(f"private theorem eq_{name} : @Pinch.{name} = @Restated.{name} := rfl")
    lines += ["", "set_option linter.unusedVariables false"]
    checked = []
    for match in re.finditer(r"^theorem (\w+)([\s\S]*?) := by sorry$", "theorem " + declarations, re.M):
        short = match[1]
        name = "Pinch." + short
        signature = match[2].strip()
        stack = []
        for pos, char in enumerate(signature):
            if char in "{[(":
                stack.append(char)
            elif char in "}])":
                require(stack and stack.pop() == {"}": "{", "]": "[", ")": "("}[char], f"Unbalanced {name}")
            elif not stack and char == ":":
                break
        else:
            raise SystemExit(f"Could not parse signature of {name}")
        args = signature[:pos].rstrip()
        body = signature[pos + 1:].strip()
        prefix = f"∀ {args},\n    " if args else ""
        lines.append(f"\ntheorem {short} : {prefix}{body} :=\n  @{name}")
        checked.append(short)
    require(checked == [t.split(".")[-1] for t in TARGETS] and len(seen) == 110, "Restatement inventory mismatch")
    lines.append("\nend Restated\n")
    lines.append("set_option pp.fullNames true\n")
    for short in checked:
        lines.append(f"#print axioms Restated.{short}")
    code = "\n".join(lines) + "\n"
    require("sorry" not in code and "import Challenge" not in code, "Restatement not independent")
    return code, [f"Restated.{s}" for s in checked]


def check_graph(graph):
    """Verify that the solution import graph is acyclic and every module is reachable."""
    parents = {}
    while len(parents) < len(graph):
        ready = [m for m, prev in graph.items() if m not in parents and prev <= parents.keys()]
        require(ready, "Import cycle or missing module in Solution graph")
        for m in ready:
            parents[m] = graph[m].union(*(parents[x] for x in graph[m]))
    require(parents["Solution"] == graph.keys() - {"Solution"}, "Unreachable proof module")


def audit():
    metadata()
    release = set(release_files())
    total = sum(p.stat().st_size for p in release)
    lean = {p for p in release if p.suffix == ".lean"}
    require(total <= 500 * 2**20 and set(SUPPORT) <= release, "Check release files and size cap")
    extra = release - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), f"Unexpected files outside docs: {extra}")
    require(
        all(Path(n).stat().st_size <= 2**20 for n in ["lakefile.toml", "comparator.json", "LICENSE"])
        and Path("formalization.yaml").stat().st_size <= 256 * 1024,
        "Configuration or license file exceeds Palomar size cap",
    )
    require(not Path("lakefile.lean").exists(), "Expected only lakefile.toml")
    challenge = Path("Challenge.lean")
    proof = {Path("Solution.lean"), *Path("Pinch").glob("*.lean")}
    require(lean == proof | {challenge, *CHECKS} and len(proof) == 132, "Unexpected Lean inventory")
    require(
        len(read(challenge).splitlines()) <= 1000 and challenge.stat().st_size <= 100 * 1024,
        "Challenge.lean exceeds hard Palomar size cap",
    )
    clean_spec = statements()
    graph = {}
    for p in sorted(lean):
        code = read(p)
        require(code.startswith("module\n") and len(code.splitlines()) <= 10000, f"Header or lines: {p}")
        if p == Path("scripts/Interface.lean"):
            continue
        scan = clean_spec if p == challenge else code
        if p in (Path("Axioms.lean"), Path("scripts/Downstream.lean")):
            scan = re.sub(r"^#print axioms [^\n]+$", "", scan, flags=re.M)
        hit = BAN.search(scan)
        require(not hit, f"Prohibited token in {p}: {hit and hit[0]}")
        if p in CHECKS:
            continue
        imports = re.findall(r"^(?:public )?import (.+)$", code, re.M)
        if p == challenge:
            require(imports == ["Mathlib"], "Challenge.lean must import only Mathlib")
            continue
        require(
            imports and all(re.fullmatch(r"Mathlib|Pinch\.\w+", n) for n in imports),
            f"Unapproved import in {p}: {imports}",
        )
        mod = ".".join(p.with_suffix("").parts)
        graph[mod] = {n for n in imports if n != "Mathlib"}
    check_graph(graph)
    print(
        f"Package: {len(release)} files, {total} bytes. Lean: {len(lean)} files, "
        f"maximum {max(len(read(p).splitlines()) for p in lean)} lines."
    )
    print(
        f"Challenge: {len(read(challenge).splitlines())} lines, {challenge.stat().st_size} bytes. "
        f"{len(TARGETS)} statement slots, none in proof files."
    )
    print(f"Solution: {len(graph)} modules, all reachable from Solution.")
    rows = manifest(lean | set(SUPPORT))
    print(f"Lean SHA256   {digest(manifest(lean).encode())}")
    print(f"Inputs SHA256 {digest(rows.encode())}", flush=True)
    return graph, rows


def capture(*cmd):
    return subprocess.check_output(cmd, encoding="utf-8").strip()


def pinned():
    version = capture("lean", "--version")
    require("version 4.36.0," in version and LEAN in version, f"Unexpected Lean: {version}")
    print(version)
    print(capture("lake", "--version"))
    deps = load("lake-manifest.json")["packages"]
    require(
        [(d["inputRev"], d["rev"]) for d in deps if d["name"] == "mathlib"] == [("v4.36.0", MATHLIB)],
        "Unexpected Mathlib pin",
    )
    lock = Path(".lake/packages/mathlib/lake-manifest.json")
    require(
        lock.is_file() and digest(lock.read_bytes()) == MATHLIB_LOCK,
        "Fetch pinned Mathlib cache first or check Mathlib lockfile",
    )
    inherited = [d for d in deps if d["inherited"]]
    require(
        len(inherited) == len(deps) - 1
        and inherited == [dict(d, inherited=True) for d in load(lock)["packages"]],
        "Inherited packages do not match Mathlib's upstream lockfile",
    )
    for d in deps:
        root = Path(".lake/packages", d["name"])
        require(root.is_dir(), f"Fetch pinned dependencies first. Missing {root}")
        git = ("git", "-C", str(root))
        require(capture(*git, "rev-parse", "HEAD") == d["rev"], f"Wrong revision for {root}")
        subprocess.run([*git, "diff", "--quiet", "HEAD", "--"], check=True)
        require(
            not capture(*git, "ls-files", "--others", "--exclude-standard", "--", "*.lean"),
            f"Untracked Lean source in {root}",
        )
        for name in ("Pinch", "Solution", "Challenge"):
            require(
                not (root / name).exists() and not (root / (name + ".lean")).exists(),
                f"Local module shadowed by {root}/{name}",
            )
    require(
        read(".lake/packages/mathlib/lean-toolchain") == read("lean-toolchain"),
        "Mathlib and project toolchains must match",
    )
    print(f"All {len(deps)} pinned dependency trees clean. Mathlib {MATHLIB}.", flush=True)


def run(label, args, env=None):
    start = time.monotonic()
    print(f"Starting {label}", flush=True)
    out = []
    with subprocess.Popen(
        args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, encoding="utf-8"
    ) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            out.append(line)
        rc = proc.wait()
    require(rc == 0, f"{label} failed with code {rc}")
    print(f"Completed {label} in {time.monotonic() - start:.2f} s", flush=True)
    return "".join(out)


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        if m:
            used = [name.strip() for name in m[2].split(",")]
            require(
                len(used) == len(set(used)) and set(used) <= set(AX),
                "Unexpected axiom report: " + line,
            )
            found.append(m[1])
    require(found == expected, f"Axiom order or coverage mismatch: {found} != {expected}")


def warnings(output, statements=False):
    expected = (
        [i for i, line in enumerate(read("Challenge.lean").splitlines(), 1)
         if line.startswith("theorem ") and line.split()[1] in {t.split(".")[-1] for t in TARGETS}]
        if statements else []
    )
    found = [line for line in output.splitlines() if "warning:" in line.lower()]
    positions = []
    for line in found:
        m = re.search(r"Challenge\.lean:(\d+):\d+: (?:warning: )?declaration uses .sorry.", line)
        require(m, f"Unexpected warning: {line}")
        positions.append(int(m[1]))
    require(sorted(positions) == expected, "Unexpected warnings or missing statement placeholders")


def build(graph, hashes):
    start = time.monotonic()
    threads = (
        "LEAN_NUM_THREADS LEAN_IMPORT_WORKERS OMP_NUM_THREADS OPENBLAS_NUM_THREADS "
        "MKL_NUM_THREADS VECLIB_MAXIMUM_THREADS BLIS_NUM_THREADS NUMEXPR_NUM_THREADS"
    )
    jobs = os.environ.get("JOBS", "")
    require(
        all(os.environ.get(t) == "1" for t in threads.split())
        and os.environ.get("PYTHONHASHSEED") == "0"
        and jobs in ("1", "2")
        and not os.environ.get("LEAN_PATH"),
        "Run via ./scripts/verify.sh (VERIFY_JOBS=1 or 2)",
    )
    workers = int(jobs)
    print(f"Up to {workers} worker(s), one thread per Lean worker, PYTHONHASHSEED=0.")
    pinned()
    lake = ["lake", "--no-cache", "--no-ansi"]
    run("cached Mathlib preflight", [*lake, "--no-build", "build", "Mathlib"])
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake")).resolve().relative_to(ROOT)
    print(f"Build directory: {work}", flush=True)
    (work / "sources.sha256").write_text(hashes, encoding="utf-8")
    (work / "modules.txt").write_text("".join(m + "\n" for m in sorted(graph)), encoding="utf-8")
    shadow, restated_names = restate()
    (work / "Restated.lean").write_text(shadow, encoding="utf-8")
    old = Path(".lake/build")
    if old.exists():
        require(not old.is_symlink(), "Unexpected symlink for project build directory")
        old.rename(work / "preexisting")
        print("Preserved previous local artifacts outside the build path.", flush=True)
    lake_env = os.environ.copy()
    lake_env["LEAN_NUM_THREADS"] = str(workers)
    out_c = run("Challenge", [*lake, "build", "Challenge"], lake_env)
    warnings(out_c, statements=True)
    out_s = run("Solution", [*lake, "build", "Solution"], lake_env)
    warnings(out_s)
    built = set(
        re.findall(
            r"Built ((?:Pinch\.\w+|Challenge|Solution))\b",
            out_c + "\n" + out_s,
        )
    )
    require(built == set(graph) | {"Challenge"}, "Incomplete clean build coverage")
    env = os.environ.copy()
    env["LEAN_PATH"] = capture("lake", "env", "printenv", "LEAN_PATH")
    project = (ROOT / ".lake/build/lib/lean").resolve()
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep)]
    for mod in [*graph, "Challenge"]:
        obj = Path(*mod.split(".")).with_suffix(".olean")
        require([p for p in paths if (p / obj).exists()] == [project], f"Missing or shadowed {mod}")
    lean = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]

    def check_lean(path, names):
        result = subprocess.run(
            [*lean, str(path)], env=env, encoding="utf-8",
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        require(result.returncode == 0, f"Lean failed on {path}:\n{result.stdout}")
        check_axioms(result.stdout, names)
        return str(path), result.stdout

    tasks = [
        (check_lean, CHECKS[0], TARGETS),
        (check_lean, work / "Restated.lean", restated_names),
        (
            check_lean,
            Path("scripts/Downstream.lean"),
            [
                "_private.scripts.Downstream.0.DownstreamCheck.moving_window_from_two_ratios",
                "_private.scripts.Downstream.0.DownstreamCheck.fixed_mesh_two_three",
            ],
        ),
    ]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(fn, *args) for fn, *args in tasks]
        for fut in futures:
            label, output = fut.result()
            print(f"--- {label} ---\n{output}", end="", flush=True)
    print(
        f"Checked {len(TARGETS)} public targets, 110 definition bodies and {len(TARGETS)} "
        "independent restatements, and downstream client applications."
    )
    lib = Path(capture("lean", "--print-prefix"), "lib/lean")
    ext = "dylib" if sys.platform == "darwin" else "so"
    out_i = run(
        "module, declaration and interface audit",
        [
            "lean", "-j1", f"--load-dynlib={lib}/libLake_shared.{ext}", "--run",
            "scripts/Interface.lean", "comparator.json", str(work / "modules.txt"),
        ],
        env,
    )
    warnings(out_i)
    require(
        "Checked module inventory for all 132 solution modules." in out_i
        and "110 model declarations match, including their definition bodies." in out_i
        and "Verified types and dependencies for all 82 comparison targets." in out_i,
        "Incomplete interface audit",
    )
    require(audit() == (graph, hashes), "Inputs changed during the build")
    print(f"All local Lean checks passed in {time.monotonic() - start:.2f} s.", flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--manifest"]:
        _, rows = audit()
        require(
            rows.encode("utf-8") == Path("docs/verification/sources.sha256").read_bytes(),
            "Verification inputs differ from docs/verification/sources.sha256",
        )
        print("Manifest matches docs/verification/sources.sha256.")
        raise SystemExit(0)
    require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest]")
    graph, rows = audit()
    build(graph, rows)
