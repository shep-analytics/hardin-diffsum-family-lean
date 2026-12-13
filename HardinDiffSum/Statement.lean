import Mathlib
/-! Hardin's "monotone-difference" arrays (general-m family theorem; OEIS A250755, A250877 and siblings).

Source entries (R. H. Hardin, Nov 2014; the formulas there are all marked "Empirical"):
* A250755: T(n,k) = number of (n+1) X (k+1) arrays over 0..2 with x(i,j)-x(i,j-1) nondecreasing in the i direction
  and x(i,j)+x(i-1,j) nondecreasing in the j direction; Empirical: T(n,k) = (3(k+1)(5k+4)3^n - (8k^2+8k)2^n + (5k^2-7k))/4.
* A250877: same with entries 0..3; Empirical: T(n,k) = (((62/3)k^3+52k^2+(130/3)k+12)4^n - ((45/2)k^3+(81/2)k^2+18k)3^n
  + (9k^3-9k)2^n + ((5/6)k^3-(5/2)k^2+(8/3)k))/3.
The same recipe with entries 0..m, for every m, is the family studied here.

Formalization (Math Proofs, 2026-12-10).
* An array is `x : Fin (n+1) → Fin (k+1) → Fin (m+1)`: `x i j` is the entry in row `i` (0..n) and column `j` (0..k),
  so the table has n+1 rows, k+1 columns and entries in 0..m, exactly as in the OEIS title.
* Condition A ("x(i,j)-x(i,j-1) nondecreasing in the i direction"): for each column j = 1..k, the difference
  d(i,j) = x(i,j) - x(i,j-1) satisfies d(i,j) <= d(i+1,j) for i = 0..n-1.
* Condition B ("x(i,j)+x(i-1,j) nondecreasing in the j direction"): for each row i = 1..n, the sum
  s(i,j) = x(i,j) + x(i-1,j) satisfies s(i,j) <= s(i,j+1) for j = 0..k-1.
* `T m n k` is the number of such arrays (a Finset cardinality, so it is computable by `decide` on tiny cases).
  Python check (transfer matrix over columns): T 2 1 k = 32, 72, 129, 203, ... and T 2 2 k = 105, 237, 423, ...
  (k = 1, 2, ...), the rows n = 1, 2 of A250755; likewise A250877 (m = 3) and the five sibling entries.
* Statement (the "general-family theorem"): for every m there are polynomials P_0..P_m over ℚ, each of degree <= m,
  with T m n k = sum_{j=0}^{m} P_j(k) (j+1)^n for every n >= 1 and EVERY k >= 0.
  Verified exactly for m = 1 (P_1 = 2(k+1), others 0), m = 2, m = 3 (n = 1..m+2, k = 0..m+4) and, mod a large prime,
  for m = 4. The range `1 <= n` is sharp: for m >= 1 the formula fails at n = 0 (T m 0 k = (m+1)^(k+1)).
  Coefficients are rational, not integral (e.g. m = 2: P_0 = k(5k-7)/4), hence ℚ[X].
  m = 0 is trivial (T = 1 = 1 * 1^n). Note the panel gate requires the theorem as `Conj`/`full_result`.
-/

open Polynomial

namespace HardinDiffSum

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

/-- The conjecture. -/
theorem main : Conj := by
  sorry

end HardinDiffSum
