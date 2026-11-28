#!/usr/bin/env python3
"""Check that our copies of formal-conjectures' RH-criteria statements (Li, Robin, Beurling-Nyman, Weil) are verbatim.

Every block between `-- FC-VERBATIM-BEGIN <name>` and `-- FC-VERBATIM-END` in the files listed in FILES must occur,
character for character, as a contiguous run of lines in formal-conjectures'
`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`, after the one normalisation we apply to both sides:
lines starting with `@[category` are dropped (that attribute lives in FC's own util package). A theorem block must
end with `:= by`, and in FC that line must be followed by `  sorry` (so the block is the whole statement).
Every name in REQUIRED must be declared (`def`/`theorem`) inside some block.

The FC file is the pinned copy `fc_pin/RiemannHypothesisEquivalents@9097e2f9.lean` (its sha256 is checked), or
`--fc PATH` for another copy, e.g. a fresh download of FC's main to see whether upstream has changed.

Usage (from problems/lean_classics):
    python3 -I scripts/fc_verbatim_check.py            # exit 0 = PASS
    python3 -I scripts/fc_verbatim_check.py --selftest # planted mutations must each FAIL; exit 0 = all caught
"""
import hashlib
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
PIN = os.path.join(PKG, "fc_pin", "RiemannHypothesisEquivalents@9097e2f9.lean")
PIN_SHA = "05d01781fc69e59489212e766b41129c437cfa40e74ec2207f6791b5a6bd408b"
FILES = ["LeanClassics/FCRHDefs.lean", "LeanClassics/FCNyman.lean", "LeanClassics/FCWeil.lean",
         "LeanClassics/FCLi.lean", "../fc_robin_lagarias/FCRobinLagarias/Robin.lean"]
REQUIRED = {"fractScalarInv", "aEStronglyMeasurable_fractScalarInv", "fractScalarInv_memLp2",
            "fractScalarInvSumL2", "weilArchimedean", "weilNonArchimedean", "IsTestFunction",
            "beurling_nyman_criterion", "weil_positivity_criterion",
            "nontrivialPosZeros", "lambda", "li_criterion", "robin_criterion"}
BEGIN = re.compile(r"^-- FC-VERBATIM-BEGIN (\S+)\s*$")
END = "-- FC-VERBATIM-END"
DECL = re.compile(r"^(?:noncomputable )?(?:def|theorem|lemma) (\S+)")


def norm(lines):
    return [l for l in lines if not l.startswith("@[category")]


def blocks(path):
    out, cur, name = [], None, None
    with open(path, encoding="utf-8", newline="") as f:
        text = f.read()
    if "\r" in text:
        raise SystemExit(f"FAIL {path}: contains CR characters")
    for i, l in enumerate(text.split("\n"), 1):
        m = BEGIN.match(l)
        if m:
            if cur is not None:
                raise SystemExit(f"FAIL {path}:{i}: nested BEGIN")
            cur, name, start = [], m.group(1), i
        elif l.rstrip() == END:
            if cur is None:
                raise SystemExit(f"FAIL {path}:{i}: END without BEGIN")
            out.append((path, start, name, cur))
            cur = None
        elif cur is not None:
            cur.append(l)
    if cur is not None:
        raise SystemExit(f"FAIL {path}: BEGIN {name} not closed")
    return out


def find_run(hay, needle):
    n = len(needle)
    return [i for i in range(len(hay) - n + 1) if hay[i:i + n] == needle]


def check(fc_path, files, pin_sha=PIN_SHA):
    """Return (failures: set of block names or tags, report lines)."""
    rep, fails = [], set()
    raw = open(fc_path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    rep.append(f"FC file {fc_path} sha256 {sha}")
    if pin_sha and sha != pin_sha:
        fails.add("PIN_SHA")
        rep.append(f"  FAIL pinned sha256 expected {pin_sha}")
    fc = norm(raw.decode("utf-8").split("\n"))
    declared = {}
    for path, start, name, body in [b for f in files for b in blocks(f)]:
        nb = norm(body)
        if nb != body:
            fails.add(name)
            rep.append(f"  FAIL {name} ({path}:{start}): our block contains a @[category line")
            continue
        hits = find_run(fc, nb) if nb else []
        ok = len(hits) >= 1
        for l in nb:
            m = DECL.match(l)
            if m:
                declared.setdefault(m.group(1), []).append(name)
        if ok and nb[-1].rstrip().endswith(":= by"):
            ok = any(i + len(nb) < len(fc) and fc[i + len(nb)].strip() == "sorry" for i in hits)
            if not ok:
                rep.append(f"  FAIL {name}: theorem block is not followed by `sorry` in FC (statement cut short?)")
        rep.append(f"  {'ok  ' if ok else 'FAIL'} {name} ({path}:{start}, {len(nb)} lines"
                   f"{', FC line ' + str(hits[0] + 1) + ' (normalised)' if hits else ''})")
        if not ok:
            fails.add(name)
    for r in sorted(REQUIRED):
        if r not in declared:
            fails.add("MISSING:" + r)
            rep.append(f"  FAIL required declaration {r} is in no verbatim block")
    return fails, rep


def selftest():
    """Plant one defect per block (and a dropped block) in temp copies; every plant must be caught by name."""
    real = [os.path.join(PKG, f) for f in FILES]
    fails, _ = check(PIN, real)
    if fails:
        print("SELFTEST cannot run: the unplanted check already fails:", sorted(fails))
        return 1
    allb = [b for f in real for b in blocks(f)]
    planted, caught = set(), set()
    with tempfile.TemporaryDirectory() as td:
        for k, (path, start, name, body) in enumerate(allb):
            # mutate one character in the middle of the block (Ioc -> Ioo style: change a letter)
            src = open(path, encoding="utf-8").read().split("\n")
            ln = start + len(body) // 2  # 1-based line of BEGIN is start; body line j is start + j
            line = src[ln]
            pos = next((i for i, ch in enumerate(line) if ch.isalnum()), None)
            if pos is None:
                ln, line = start + 1, src[start + 1]
                pos = next(i for i, ch in enumerate(line) if ch.isalnum())
            ch = line[pos]
            line = line[:pos] + ("X" if ch != "X" else "Y") + line[pos + 1:]
            src[ln] = line
            tmp = os.path.join(td, f"plant{k}_" + os.path.basename(path))
            open(tmp, "w", encoding="utf-8").write("\n".join(src))
            files = [tmp if f == path else f for f in real]
            f2, _ = check(PIN, files)
            planted.add(name)
            if name in f2:
                caught.add(name)
            print(f"plant mutate {name}: {'RED (caught)' if name in f2 else 'GREEN (MISSED)'}")
        # drop the weil_positivity_criterion block markers -> MISSING
        for path in real:
            s = open(path, encoding="utf-8").read()
            if "FC-VERBATIM-BEGIN weil_positivity_criterion" in s:
                tmp = os.path.join(td, "drop_" + os.path.basename(path))
                open(tmp, "w", encoding="utf-8").write(
                    s.replace("-- FC-VERBATIM-BEGIN weil_positivity_criterion", "-- dropped"))
                # remove the now-unmatched END that followed it
                t = open(tmp, encoding="utf-8").read().split("\n")
                i = next(j for j, l in enumerate(t) if l == "-- dropped")
                j = next(j for j in range(i, len(t)) if t[j].rstrip() == END)
                del t[j]
                open(tmp, "w", encoding="utf-8").write("\n".join(t))
                f2, _ = check(PIN, [tmp if f == path else f for f in real])
                planted.add("MISSING:weil_positivity_criterion")
                if "MISSING:weil_positivity_criterion" in f2:
                    caught.add("MISSING:weil_positivity_criterion")
                print(f"plant drop weil_positivity_criterion: "
                      f"{'RED (caught)' if 'MISSING:weil_positivity_criterion' in f2 else 'GREEN (MISSED)'}")
        # a corrupted FC pin must fail the sha check
        bad = os.path.join(td, "fc_bad.lean")
        open(bad, "wb").write(open(PIN, "rb").read().replace(b"Set.Ioc 0 1", b"Set.Ioo 0 1", 1))
        f2, _ = check(bad, real)
        planted.add("PIN_SHA")
        if "PIN_SHA" in f2:
            caught.add("PIN_SHA")
        print(f"plant corrupt pin: {'RED (caught)' if 'PIN_SHA' in f2 else 'GREEN (MISSED)'}")
        # a truncated theorem statement must fail
        for path in real:
            s = open(path, encoding="utf-8").read().split("\n")
            if "-- FC-VERBATIM-BEGIN beurling_nyman_criterion" in s:
                i = s.index("-- FC-VERBATIM-BEGIN beurling_nyman_criterion")
                j = next(j for j in range(i, len(s)) if s[j].rstrip() == END)
                s = s[:i + 1] + [s[i + 1].replace(" ↔", " ↔ True := by")] + s[j:]
                tmp = os.path.join(td, "trunc_" + os.path.basename(path))
                open(tmp, "w", encoding="utf-8").write("\n".join(s))
                f2, _ = check(PIN, [tmp if f == path else f for f in real])
                planted.add("TRUNC:beurling_nyman_criterion")
                if "beurling_nyman_criterion" in f2:
                    caught.add("TRUNC:beurling_nyman_criterion")
                print(f"plant truncate beurling_nyman_criterion: "
                      f"{'RED (caught)' if 'beurling_nyman_criterion' in f2 else 'GREEN (MISSED)'}")
    print(f"PLANTS RED: {len(caught)} of {len(planted)}")
    missed = planted - caught
    if missed:
        print("MISSED:", sorted(missed))
        return 1
    return 0


def main():
    args = sys.argv[1:]
    if args == ["--selftest"]:
        sys.exit(selftest())
    fc, pin_sha = PIN, PIN_SHA
    if len(args) == 2 and args[0] == "--fc":
        fc, pin_sha = args[1], None
    elif args:
        raise SystemExit(__doc__)
    files = [os.path.join(PKG, f) for f in FILES]
    for f in files:
        rep_sha = hashlib.sha256(open(f, "rb").read()).hexdigest()
        print(f"checked file {os.path.relpath(f, PKG)} sha256 {rep_sha}")
    fails, rep = check(fc, files, pin_sha)
    print("\n".join(rep))
    print("VERDICT", "FAIL " + ",".join(sorted(fails)) if fails else "PASS")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
