#!/usr/bin/env python3
"""Statement fidelity for this package: formal-conjectures' Li, Beurling-Nyman and Weil criteria and their `_rhs` forms, verbatim.

Runs controls/fc_verbatim_check.py (rh-lab's checker, unchanged) with this package's file layout: every block between
`-- FC-VERBATIM-BEGIN <label>` and `-- FC-VERBATIM-END` in the files below must occur character for character in
formal-conjectures' `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (lines starting `@[category` dropped on
both sides), and each required statement must be declared inside some block. One normalisation on the FC side only:
FC writes `li_criterion_rhs` on one line ending ` := by sorry`; such a line is split into `... := by` and `  sorry`.

    python3 -I controls/fc_criteria_fidelity.py              # against the pinned copy in controls/fc_pin/ (sha256 checked)
    python3 -I controls/fc_criteria_fidelity.py --fc PATH    # against a fresh formal-conjectures checkout's file
    python3 -I controls/fc_criteria_fidelity.py --selftest   # planted mutations must each FAIL, plus one dropped
                                                             # block per `_rhs` statement (compared as sets)
"""
import importlib.util
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("fc_verbatim_check", os.path.join(HERE, "fc_verbatim_check.py"))
fc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fc)
fc.PKG = os.path.dirname(HERE)
fc.PIN = os.path.join(HERE, "fc_pin", "RiemannHypothesisEquivalents@9097e2f9.lean")
fc.FILES = ["LeanClassics/FCRHDefs.lean", "LeanClassics/FCNyman.lean", "LeanClassics/FCWeil.lean",
            "LeanClassics/FCLi.lean", "FCRhsGRHLi/Basic.lean"]
RHS_LABELS = {"rhs_li": "li_criterion_rhs", "rhs_beurling_nyman": "beurling_nyman_criterion_rhs",
              "rhs_weil_positivity": "weil_positivity_criterion_rhs"}
OURS = "FCRhsGRHLi/Basic.lean"
fc.REQUIRED = (fc.REQUIRED - {"robin_criterion"}) | set(RHS_LABELS.values())

_base_norm = fc.norm
SUFFIX = " := by sorry"


def norm(lines):
    out = []
    for l in _base_norm(lines):
        if l.endswith(SUFFIX):
            out += [l[: -len(" sorry")], "  sorry"]
        else:
            out.append(l)
    return out


fc.norm = norm


def drop_plants():
    real = [os.path.join(fc.PKG, f) for f in fc.FILES]
    ours = os.path.join(fc.PKG, OURS)
    planted, caught = set(), set()
    with tempfile.TemporaryDirectory() as td:
        for label, name in RHS_LABELS.items():
            t = open(ours, encoding="utf-8").read().split("\n")
            i = t.index(f"-- FC-VERBATIM-BEGIN {label}")
            j = next(j for j in range(i, len(t)) if t[j].rstrip() == fc.END)
            del t[j]
            t[i] = "-- dropped"
            tmp = os.path.join(td, f"drop_{name}.lean")
            open(tmp, "w", encoding="utf-8").write("\n".join(t))
            f2, _ = fc.check(fc.PIN, [tmp if f == ours else f for f in real])
            planted.add(name)
            if f"MISSING:{name}" in f2:
                caught.add(name)
            print(f"plant drop {name}: {'RED (caught)' if name in caught else 'GREEN (MISSED)'}")
    print(f"RHS DROP PLANTS RED: {len(caught)} of {len(planted)}")
    return 0 if caught == planted else 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        r1 = fc.selftest()
        r2 = drop_plants()
        sys.exit(1 if (r1 or r2) else 0)
    fc.main()
