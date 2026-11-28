/-
Part of zeta-23-lean (https://github.com/anthropics/zeta-23-lean) at commit
e1a4e6508154ea59f030480661590a9fe3018011, file Zeta23/FromPNTPlus/Mathlib/Algebra/Notation/Support.lean. Copyright (c) 2026 Anthropic, PBC.
Released under the Apache License, Version 2.0 (LICENSE.zeta23, NOTICE.zeta23); not relicensed.
Ported to Lean v4.35.0 / Mathlib 56a005855ea1 in ChironTheCentaur/rh-lab (problems/zeta23_v435/zeta23/Zeta23/FromPNTPlus/Mathlib/Algebra/Notation/Support.lean at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1);
changes for the port, if any, are inside proofs or import lines. Any original header follows.
-/
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint
tooling (import Architect, blueprint_comment blocks, @[blueprint ...] attributes),
redirected intra-project imports to Zeta23.FromPNTPlus.*.  Mathematical content unchanged.
Modified 2026 by Anthropic PBC.
-/
import Mathlib.Algebra.Notation.Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
