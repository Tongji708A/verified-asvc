# Verified aSVC Aggregatable Subvector Commitments & Stateless Ledgers in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-asvc/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-asvc/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Authenticated Scalable Verifiable Cryptocurrency* (introducing **aSVC**: Aggregatable Subvector Commitments) by Alin Tomescu, Ittai Abraham, Vitalik Buterin, Justin Drake, Dankrad Feist, and Dmitry Khovratovich (EUROCRYPT 2020, Part I, LNCS 12105, pp. 68–98 / [IACR ePrint 2020/527](https://eprint.iacr.org/2020/527)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **aSVC** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **`O(1)` Lagrange Delta Updates (`LagrangeBasisVectorCommit.lean`)**: Proves `L_i(ω^i) = 1 ∧ (j ≠ i → L_i(ω^j) = 0)` implies `V(X) + Δv · L_i(X)` shifts coordinate `i` by `Δv` while leaving every `j ≠ i` untouched!
- **`O(1)` Cross-Account Witness Update (`UpdatableWitnessCrossRatio.lean`)**: Proves that when coordinate `i ≠ j` changes by `Δv`, `(V'(X) - v_j) = (V(X) - v_j) + Δv · L_i(X)` where `L_i(ω^j) = 0` ensures `(X - ω^j)` divides `L_i(X)`!
- **Partial-Fraction Subvector Aggregation (`SubvectorPartialFractionAgg.lean`)**: Proves `c_1 (X - ω_2) + c_2 (X - ω_1) = 1` combines two point quotients into an exact degree-2 `(X - ω_1)(X - ω_2)` subvector quotient.
- **Self-Update vs. Cross-Update Dichotomy (`ASVCSoundnessExtractor.lean`)**: Formalizes why applying the cross-account quotient formula `(L_i(X) - 0)/(X - ω^j)` at `j = i` fails (`L_i(ω^i) = 1 ≠ 0`, leaving remainder `1`!), whereas `(L_i(X) - 1)/(X - ω^i)` restores exact self-witness updatability!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Lagrange-basis commitment `V(X) = ∑ v_i L_i(X)` enabling `O(1)` single-coordinate delta updates `V'(X) = V(X) + Δv · L_i(X)` | `L0_eval_self_one`, `L0_eval_other_zero`, `L1_eval_self_one`, `L1_eval_other_zero`, `vecPoly_interpolates_both`, `o1_delta_update_slot0` | [`LagrangeBasisVectorCommit.lean`](VerifiedASVC/LagrangeBasisVectorCommit.lean) |
| aSVC's `O(1)` witness maintenance formula updating `w_j` when `j ≠ i` is modified via `(L_i(X) - 0)/(X - ω^j)` | `cross_update_quotient_identity`, `self_lagrange_minus_one_factors`, `self_update_quotient_identity`, `chained_updates_additive`, `stateless_validator_holds_zero_accounts` | [`UpdatableWitnessCrossRatio.lean`](VerifiedASVC/UpdatableWitnessCrossRatio.lean) |
| Partial-fraction identity combining individual KZG witnesses `w_i` (`i ∈ I`) into one `O(1)` subvector quotient `w_I` | `bezout_partial_fraction_two_roots`, `subvector_quotient_from_point_quotients`, `subvector_opening_forces_v0`, `subvector_opening_forces_v1`, `subvector_proof_single_element` | [`SubvectorPartialFractionAgg.lean`](VerifiedASVC/SubvectorPartialFractionAgg.lean) |
| Zero-denominator `i = j` witness-update pitfall (`ω^i - ω^j = 0` requiring derivative `L_i'(ω^i)`!) and subvector binding proof | `naive_self_update_without_minus_one_fails`, `duplicate_subvector_root_blocks_bezout`, `asvc_value_binding_at_root`, `trapdoor_tau_leak_subvector_forgery` | [`ASVCSoundnessExtractor.lean`](VerifiedASVC/ASVCSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Remainder-`1` Soundness Failure If Cross-Update Formula Is Applied to Self-Index `j = i` ([`ASVCSoundnessExtractor.lean`](VerifiedASVC/ASVCSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: For `j ≠ i`, `L_i(ω^j) = 0` so `(X - ω^j) ∣ L_i(X)`, whereas at `j = i`, `L_i(ω^i) = 1` so `L_i(X)` is **not** divisible by `(X - ω^i)`—naively reusing the cross-update formula corrupts the sender's own witness!
   - **Our Solution**: We prove `L_i(ω^i) = 1` obstructs `L_i(X) = q(X)(X - ω^i)` in `[Nontrivial R]` and formalize the exact self-update quotient `(L_i(X) - 1) = u_{i,i}(X) · (X - ω^i)`.
2. **Distinct-Root Requirement in Partial-Fraction Aggregation ([`SubvectorPartialFractionAgg.lean`](VerifiedASVC/SubvectorPartialFractionAgg.lean))**:
   - **Open Problem During Verification**: Duplicate indices `ω_1 = ω_2` in subvector `I` make `(ω_1 - ω_2)` non-invertible.
   - **Our Solution**: We prove exact Bezout partial-fraction decomposition under `(ω_1 - ω_2) * inv = 1`.

## Scope

This repository mechanizes Lagrange-basis `O(1)` commitment updates, cross-account and self-account witness maintenance, partial-fraction subvector aggregation, and evaluation binding of aSVC.

## Axiom Audit

[`VerifiedASVC/Audit/Axioms.lean`](VerifiedASVC/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedASVC/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_asvc,
  author       = {Xu, Hao},
  title        = {{Verified aSVC}: A {Lean~4} Formalization of {Lagrange}-Basis Vector Updates, $\mathcal{O}(1)$ Cross-Account Witness Maintenance, Partial-Fraction Subvector Aggregation, and Self-Update Guards},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-asvc}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Authenticated Scalable Verifiable Cryptocurrency* (introducing **aSVC**: Aggregatable Subvector Commitments) by Alin Tomescu, Ittai Abraham, Vitalik Buterin, Justin Drake, Dankrad Feist, and Dmitry Khovratovich (EUROCRYPT 2020, Part I, LNCS 12105, pp. 68–98 / [IACR ePrint 2020/527](https://eprint.iacr.org/2020/527)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
