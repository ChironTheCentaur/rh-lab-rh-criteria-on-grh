/-
Part of zeta-23-lean (https://github.com/anthropics/zeta-23-lean) at commit
e1a4e6508154ea59f030480661590a9fe3018011, file Zeta23/Prelude/InstancePriorities.lean. Copyright (c) 2026 Anthropic, PBC.
Released under the Apache License, Version 2.0 (LICENSE.zeta23, NOTICE.zeta23); not relicensed.
Ported to Lean v4.35.0 / Mathlib 56a005855ea1 in ChironTheCentaur/rh-lab (problems/zeta23_v435/zeta23/Zeta23/Prelude/InstancePriorities.lean at commit 2be20d2076a8609cd63d727b6a2e575dca16e6f1);
changes for the port, if any, are inside proofs or import lines. Any original header follows.
-/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Prelude/InstancePriorities.lean — instance-search hygiene shared by the RvM / PNT⁺ layer.

THE PROBLEM (diagnosed with `set_option trace.Meta.synthInstance true`): once
`Mathlib.Algebra.Lie.OfAssociative` is in scope together with the RCLike normed-algebra instances (as happens in
the import closure of Zeta23.RvM.LocalCount / ReZeroCount / Unconditional), the goal `Module ℝ ℂ` that arises
while resolving `IsBoundedSMul ℝ ℂ` is answered first by
  LieAlgebra.toModule ← LieAlgebra.ofAssociativeAlgebra ← RCLike.toNormedAlgebra,
and that `Module ℝ ℂ` term is not definitionally equal, at instance transparency, to the one carried by
`NormedSpace ℝ ℂ` (InnerProductSpace path).  Consequently `NormedSpace.toIsBoundedSMul` and
`NormedSpace.toNormSMulClass` fail to unify, `ContinuousSMul ℝ ℂ` cannot be synthesized, and every statement of
the form `HasDerivAt (f : ℝ → ℂ) _ _` fails to elaborate downstream (deterministically — not a timeout).
A file-local workaround is `attribute [-instance] LieAlgebra.ofAssociativeAlgebra`.

THE FIX: demote `LieAlgebra.toModule` to low priority, so `Complex.instModule` / the NormedSpace path is tried
first.  This is an instance-search-order change only: no definition or theorem statement changes, the Lie
instance remains available, and the re-prioritisation persists to every importer of this file (a
module importing this + Zeta23.RvM.LocalCount, in either order, elaborates the HasDerivAt probe that fails without
it).  Imported by Zeta23/RvM/LocalCount.lean, Zeta23/RvM/BacklundDefs.lean and Zeta23/FromPNTPlus/StrongPNTPrefix.lean.
If a future Mathlib demotes/removes `LieAlgebra.ofAssociativeAlgebra` as a global instance, this file can be
deleted.
-/
import Mathlib.Algebra.Lie.OfAssociative

attribute [instance 10] LieAlgebra.toModule
