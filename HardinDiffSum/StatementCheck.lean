import Mathlib
import HardinDiffSum.FULL_PROOF

/-! Statement check. Everything from the namespace PanelRef on is the verbatim problem statement plus a theorem
    deriving it from the proof in FULL_PROOF.lean. It typechecks only if the proved theorem is definitionally the statement. -/

/-! REFERENCE STATEMENT (appended by the checking pipeline). Verbatim copy of Statement.lean (definitions and Conj). -/
open Polynomial

namespace PanelRef

/-- `x` is a valid array: condition A (column differences `x(i,j)-x(i,j-1)` nondecreasing going down)
and condition B (`x(i,j)+x(i-1,j)` nondecreasing going right). Rows are indexed by `Fin (n+1)`, columns by `Fin (k+1)`. -/
def Valid (m n k : ℕ) (x : Fin (n + 1) → Fin (k + 1) → Fin (m + 1)) : Prop :=
  (∀ (i : Fin n) (j : Fin k),
      (x i.castSucc j.succ : ℤ) - (x i.castSucc j.castSucc : ℤ) ≤
        (x i.succ j.succ : ℤ) - (x i.succ j.castSucc : ℤ)) ∧
  (∀ (i : Fin n) (j : Fin k),
      (x i.succ j.castSucc : ℤ) + (x i.castSucc j.castSucc : ℤ) ≤
        (x i.succ j.succ : ℤ) + (x i.castSucc j.succ : ℤ))

instance (m n k : ℕ) : DecidablePred (Valid m n k) := by
  unfold Valid; infer_instance

/-- `T m n k`: the number of valid `(n+1) × (k+1)` arrays with entries in `0..m`. -/
def T (m n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1) → Fin (k + 1) → Fin (m + 1))).filter (Valid m n k)).card

/-- General-family theorem: for every `m`, `T m n k` is an exponential polynomial
`∑_{j=0}^{m} P_j(k) (j+1)^n` with polynomials `P_j ∈ ℚ[k]` of degree `≤ m`, for all `n ≥ 1` and all `k ≥ 0`. -/
def Conj : Prop :=
  ∀ m : ℕ, ∃ P : Fin (m + 1) → ℚ[X], (∀ j, (P j).natDegree ≤ m) ∧
    ∀ n k : ℕ, 1 ≤ n →
      (T m n k : ℚ) = ∑ j : Fin (m + 1), (P j).eval (k : ℚ) * (((j : ℕ) : ℚ) + 1) ^ n

end PanelRef

theorem panel_full_check : PanelRef.Conj := by unfold PanelRef.Conj; exact @HardinDiffSum.full_result

#print axioms HardinDiffSum.full_result
#print axioms panel_full_check
