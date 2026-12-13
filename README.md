# Hardin's difference–sum arrays: the general-m exponential–polynomial formula, in Lean 4

This repository contains a machine-checked Lean 4 + Mathlib proof of a family theorem about the arrays in R. H. Hardin's OEIS entries A250755 (entries 0..2) and A250877 (entries 0..3), and of the exact closed formulas for those two entries. Hardin's formulas are marked "Empirical" on OEIS. The proofs here use only the standard axioms and no `sorry`.

## The theorem

Let T(m, n, k) be the number of (n+1) × (k+1) arrays x with entries in {0, …, m} such that

- (A) x(i,j) − x(i,j−1) is nondecreasing down each column (in the i direction), and
- (B) x(i,j) + x(i−1,j) is nondecreasing along each row (in the j direction).

Then for **every** m there are polynomials P₀, …, P_m ∈ ℚ[X], each of degree at most m, such that

    T(m, n, k) = Σ_{j=0}^{m} P_j(k) · (j+1)^n     for all n ≥ 1 and k ≥ 0.

(The formula is false at n = 0 for k ≥ 2, so n ≥ 1 is needed.) The Lean statement is `HardinDiffSum.Conj`; the proof is `HardinDiffSum.full_result : Conj` for all m at once, by a structural argument with no case-by-case computation.

The two companion files prove the exact formulas Hardin conjectured:

- A250755 (m = 2): T(n,k) = (3(k+1)(5k+4)·3^n − (8k²+8k)·2^n + (5k²−7k)) / 4, for n ≥ 1, k ≥ 0 (`Two.lean`, `T_two_closed`).
- A250877 (m = 3): T(n,k) = ( ((62/3)k³ + 52k² + (130/3)k + 12)·4^n − ((45/2)k³ + (81/2)k² + 18k)·3^n + (9k³ − 9k)·2^n + ((5/6)k³ − (5/2)k² + (8/3)k) ) / 3, for n ≥ 1, k ≥ 0 (`Three.lean`, `T_three_closed`).

Orientation was checked against OEIS (T(2,1,2) = 72 and T(2,2,1) = 105, matching Hardin's T(1,2) = 72 and T(2,1) = 105). Same-rule entries of the family are A250748–A250762 (m = 2) and A250869–A250884 (m = 3); the formulas and recurrences listed there follow from the closed forms above by direct algebra, but only the two closed forms and the general theorem are proved in Lean here.

## What this does not claim

- Only the sum-rule family above. The entries A250611, A250656, A250742, A250812 and A250853 use a different second rule and are **not** covered.
- No statement about any argument outside the Lean files. Everything claimed here is what Lean checks: `Conj`, `T_two_closed` and `T_three_closed`.
- Not new if someone else has proved it. In a prior-art search on 2026-12-11 (OEIS, GitHub, arXiv) we found no public proof of these formulas or of the general-m statement, but absence from our search is not a guarantee.

## How this was produced

The Lean proofs were found by an AI coding agent (OpenAI Codex) in an automated pipeline run by Alexander Sheppert, and checked by the Lean kernel. A second AI auditor re-typed the statement from the OEIS wording, checked it against the OEIS data (every b-file value of A250755 and A250877, and all same-rule siblings, by independent brute force) and confirmed the Lean definitions match. The tools involved were Claude Code, Codex, Grok Build and Antigravity; Lean did the checking. **No human mathematician has reviewed this, and it has not been refereed. Human expert review is still pending.**

## Credit

R. H. Hardin defined the sequences and found the empirical formulas (OEIS, Nov 2014); Colin Barker added generating-function and recurrence conjectures to the entries. The Lean proofs were produced as described above.

## Layout

| File | Contents | Main declarations |
|---|---|---|
| `HardinDiffSum/Statement.lean` | bare statement (`main` is `sorry` by design) | `Valid`, `T`, `Conj` |
| `HardinDiffSum/FULL_PROOF.lean` | complete proof of the general theorem | `full_result : Conj` |
| `HardinDiffSum/Two.lean` | m = 1 and the m = 2 closed form (A250755) | `binary_T_linear`, `T_two_closed` |
| `HardinDiffSum/Three.lean` | finite determination and the m = 3 closed form (A250877) | `formula_of_initial_grid`, `T_three_closed` |
| `HardinDiffSum/StatementCheck.lean` | the statement re-typed verbatim, derived from `full_result` (`panel_full_check`) | `panel_full_check` |

Each proof file is self-contained (`import Mathlib` only, except `StatementCheck`) and repeats the statement's definitions verbatim. `SHA256SUMS` lists the checksums of the four Lean files as they were checked. `StatementCheck.lean` typechecks only if the proved theorem is definitionally the stated one.

## Versions (pinned)

- Lean `leanprover/lean4:v4.36.0-rc1` (`lean-toolchain`)
- Mathlib commit `625d8914199bc567cca9b91f90e8e5afafa5ae51` (tag `v4.36.0-rc1`; `lakefile.toml`, `lake-manifest.json`). The lakefile sets `maxSynthPendingDepth = 3`, which the proofs were developed with.

## Build and check

Requires [elan](https://github.com/leanprover/elan). Then

    lake exe cache get      # prebuilt Mathlib (several GB)
    lake build
    lake env lean Checks/AxiomsFULL_PROOF.lean   # likewise AxiomsTwo.lean, AxiomsThree.lean

or simply `scripts/check_lean.sh`. On a shared machine, limit resources, for example `nice -n 15 env LEAN_NUM_THREADS=2 lake build`. `HardinDiffSum/Statement.lean` contains `sorry` on purpose and is a separate, non-default library (`lake build HardinDiffSumStatementOnly`).

Expected output: every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. A clean build of exactly this tree (Mathlib from the official cache, Lean v4.36.0-rc1) succeeded on 2026-12-13.

## License

MIT (see `LICENSE`).
