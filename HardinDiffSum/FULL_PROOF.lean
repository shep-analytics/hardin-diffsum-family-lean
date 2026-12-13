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

abbrev Column (m n : ℕ) := Fin (n+1) → Fin (m+1)

def Compatible {m n : ℕ} (a b : Column m n) : Prop :=
  ∀ i : Fin n,
    (b i.castSucc : ℤ) - (a i.castSucc : ℤ) ≤
      (b i.succ : ℤ) - (a i.succ : ℤ) ∧
    (a i.succ : ℤ) + (a i.castSucc : ℤ) ≤
      (b i.succ : ℤ) + (b i.castSucc : ℤ)

def edge {m n : ℕ} (a b : Column m n) : ℕ :=
  @ite ℕ (Compatible a b) (by unfold Compatible; infer_instance) 1 0


theorem valid_iff_columns (m n k : ℕ)
    (x : Fin (n+1) → Fin (k+1) → Fin (m+1)) :
    Valid m n k x ↔ ∀ j : Fin k, Compatible (fun i => x i j.castSucc) (fun i => x i j.succ) := by
  unfold Valid Compatible
  constructor
  · rintro ⟨hA, hB⟩ j i
    exact ⟨hA i j, hB i j⟩
  · intro h
    exact ⟨fun i j => (h j i).1, fun i j => (h j i).2⟩

def walk {S : Type} [Fintype S] (W : S → S → ℕ) : ℕ → S → ℕ
  | 0, _ => 1
  | k+1, a => ∑ b, W a b * walk W k b

theorem walk_eq_sum {S : Type} [Fintype S] (W : S → S → ℕ) (k : ℕ) (a : S) :
    walk W k a = ∑ f : Fin k → S,
      ∏ i : Fin k, W ((Fin.cons a f : Fin (k+1) → S) i.castSucc) (f i) := by
  induction k generalizing a with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => S))
    intro p
    rcases p with ⟨b, f⟩
    simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.castSucc_succ]

def mirror (m n k : ℕ) : ℕ := ∑ a : Column m n, walk edge k a

theorem indicator_valid (m n k : ℕ)
    (x : Fin (n+1) → Fin (k+1) → Fin (m+1)) :
    (if Valid m n k x then 1 else 0) =
      ∏ j : Fin k, edge (fun i => x i j.castSucc) (fun i => x i j.succ) := by
  classical
  by_cases h : Valid m n k x
  · have hc := (valid_iff_columns m n k x).mp h
    simp [h, edge, hc]
  · rw [ite_eq_right h]
    have hc := mt (valid_iff_columns m n k x).mpr h
    push Not at hc
    obtain ⟨j, hj⟩ := hc
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [edge, hj])

theorem T_eq_mirror (m n k : ℕ) : T m n k = mirror m n k := by
  classical
  unfold T
  rw [Finset.card_filter]
  simp_rw [indicator_valid]
  unfold mirror
  simp_rw [walk_eq_sum]
  rw [← Fintype.sum_prod_type']
  let e : (Column m n × (Fin k → Column m n)) ≃
      (Fin (n+1) → Fin (k+1) → Fin (m+1)) :=
    (Fin.consEquiv (fun _ : Fin (k+1) => Column m n)).trans (Equiv.piComm (fun _ _ => Fin (m+1)))
  symm
  apply Fintype.sum_equiv e
  intro p
  rcases p with ⟨a, f⟩
  apply Finset.prod_congr rfl
  intro j hj
  rfl

theorem compatible_refl {m n : ℕ} (a : Column m n) : Compatible a a := by
  intro i
  constructor <;> omega

theorem compatible_eq_or_last_lt {m n : ℕ} (hn : 1 ≤ n)
    {a b : Column m n} (h : Compatible a b) :
    a = b ∨ a (Fin.last n) < b (Fin.last n) := by
  by_cases he : a = b
  · exact Or.inl he
  right
  by_contra hlt
  have hm : Monotone (fun i => (b i : ℤ) - (a i : ℤ)) :=
    Fin.monotone_iff_le_succ.mpr (fun i => (h i).1)
  have hu (i : Fin (n+1)) : (b i : ℤ) - (a i : ℤ) ≤ 0 := by
    have hi := hm (Fin.le_last i)
    dsimp only at hi
    have hb : (b (Fin.last n) : ℕ) ≤ (a (Fin.last n) : ℕ) := by
      simpa only [not_lt, Fin.le_iff_val_le_val] using hlt
    omega
  let z : Fin n := ⟨0, hn⟩
  have hb := (h z).2
  have hu1 := hu z.succ
  have hz : z.castSucc = 0 := rfl
  have h0 : 0 ≤ (b 0 : ℤ) - (a 0 : ℤ) := by
    rw [hz] at hb
    omega
  apply he
  funext i
  apply Fin.ext
  have hl := hm (Fin.zero_le i)
  dsimp only at hl
  have hi := hu i
  omega

def jump {m n : ℕ} (a b : Column m n) : ℕ :=
  if a = b then 0 else edge a b

def RowCompatible {m k : ℕ} (a b : Fin (k+1) → Fin (m+1)) : Prop :=
  ∀ j : Fin k,
    (a j.succ : ℤ) - (a j.castSucc : ℤ) ≤
      (b j.succ : ℤ) - (b j.castSucc : ℤ) ∧
    (b j.castSucc : ℤ) + (a j.castSucc : ℤ) ≤
      (b j.succ : ℤ) + (a j.succ : ℤ)

def rowEdge {m k : ℕ} (a b : Fin (k+1) → Fin (m+1)) : ℕ :=
  @ite ℕ (RowCompatible a b) (by unfold RowCompatible; infer_instance) 1 0

theorem valid_iff_rows (m n k : ℕ)
    (x : Fin (n+1) → Fin (k+1) → Fin (m+1)) :
    Valid m n k x ↔ ∀ i : Fin n, RowCompatible (x i.castSucc) (x i.succ) := by
  unfold Valid RowCompatible
  constructor
  · rintro ⟨hA, hB⟩ i j
    exact ⟨hA i j, hB i j⟩
  · intro h
    exact ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩

theorem indicator_valid_rows (m n k : ℕ)
    (x : Fin (n+1) → Fin (k+1) → Fin (m+1)) :
    (if Valid m n k x then 1 else 0) =
      ∏ i : Fin n, rowEdge (x i.castSucc) (x i.succ) := by
  classical
  by_cases h : Valid m n k x
  · have hc := (valid_iff_rows m n k x).mp h
    simp [h, rowEdge, hc]
  · rw [ite_eq_right h]
    have hc := mt (valid_iff_rows m n k x).mpr h
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [rowEdge, hi])

def rowMirror (m n k : ℕ) : ℕ :=
  ∑ a : Fin (k+1) → Fin (m+1), walk rowEdge n a

theorem T_eq_rowMirror (m n k : ℕ) : T m n k = rowMirror m n k := by
  classical
  unfold T
  rw [Finset.card_filter]
  simp_rw [indicator_valid_rows]
  unfold rowMirror
  simp_rw [walk_eq_sum]
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin (k+1) → Fin (m+1)))
  intro p
  rcases p with ⟨a, f⟩
  apply Finset.prod_congr rfl
  intro j hj
  rfl

def rowDiff {m k : ℕ} (a : Fin (k+1) → Fin (m+1)) (j : Fin k) : ℤ :=
  (a j.succ : ℤ) - (a j.castSucc : ℤ)

theorem rowCompatible_iff_abs {m k : ℕ} (a b : Fin (k+1) → Fin (m+1)) :
    RowCompatible a b ↔ ∀ j, |rowDiff a j| ≤ rowDiff b j := by
  unfold RowCompatible rowDiff
  constructor
  · intro h j
    have h' := h j
    rw [abs_le]
    constructor <;> omega
  · intro h j
    have h' := (abs_le.mp (h j))
    constructor <;> omega

theorem rowCompatible_monotone_right {m k : ℕ} {a b : Fin (k+1) → Fin (m+1)}
    (h : RowCompatible a b) : Monotone b := by
  apply Fin.monotone_iff_le_succ.mpr
  intro j
  have hj := (rowCompatible_iff_abs a b).mp h j
  have ha := abs_nonneg (rowDiff a j)
  unfold rowDiff at hj ha
  simp only [Fin.le_iff_val_le_val]
  omega

theorem rowCompatible_iff_diff_le {m k : ℕ} {a b : Fin (k+1) → Fin (m+1)}
    (ha : Monotone a) : RowCompatible a b ↔ ∀ j, rowDiff a j ≤ rowDiff b j := by
  rw [rowCompatible_iff_abs]
  have hn (j : Fin k) : 0 ≤ rowDiff a j := by
    have h := ha (Fin.castSucc_le_succ j)
    unfold rowDiff
    simp only [Fin.le_iff_val_le_val] at h
    omega
  simp only [abs_of_nonneg (hn _)]

theorem rowDiff_sum {m k : ℕ} (a : Fin (k+1) → Fin (m+1)) :
    (∑ j, rowDiff a j) = (a (Fin.last k) : ℤ) - (a 0 : ℤ) := by
  simp only [rowDiff, Finset.sum_sub_distrib]
  have h0 := Fin.sum_univ_succ (fun i : Fin (k+1) => (a i : ℤ))
  have h1 := Fin.sum_univ_castSucc (fun i : Fin (k+1) => (a i : ℤ))
  omega

theorem rowCompatible_span_le {m k : ℕ} {a b : Fin (k+1) → Fin (m+1)}
    (h : RowCompatible a b) :
    (a (Fin.last k) : ℤ) - (a 0 : ℤ) ≤ (b (Fin.last k) : ℤ) - (b 0 : ℤ) := by
  rw [← rowDiff_sum a, ← rowDiff_sum b]
  exact Finset.sum_le_sum (fun j hj => (h j).1)

theorem rowCompatible_eq_diff_of_span_eq {m k : ℕ}
    {a b : Fin (k+1) → Fin (m+1)} (h : RowCompatible a b)
    (he : (a (Fin.last k) : ℤ) - (a 0 : ℤ) = (b (Fin.last k) : ℤ) - (b 0 : ℤ)) :
    rowDiff a = rowDiff b := by
  have hs : (∑ j, (rowDiff b j - rowDiff a j)) = 0 := by
    rw [Finset.sum_sub_distrib, rowDiff_sum, rowDiff_sum, he, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sub_nonneg.mpr (h j).1)).mp hs
  funext j
  exact (sub_eq_zero.mp (hz j (Finset.mem_univ j))).symm

theorem rowCompatible_abs_sum_le {m k : ℕ} {a b : Fin (k+1) → Fin (m+1)}
    (h : RowCompatible a b) : (∑ j, |rowDiff a j|) ≤ m := by
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    (rowCompatible_iff_abs a b).mp h j)
  rw [rowDiff_sum] at hs
  have hb := (b (Fin.last k)).isLt
  omega

theorem rowDiff_eq_iff_translation {m k : ℕ} (a b : Fin (k+1) → Fin (m+1)) :
    rowDiff a = rowDiff b ↔ ∀ i, (a i : ℤ) - (b i : ℤ) = (a 0 : ℤ) - (b 0 : ℤ) := by
  constructor
  · intro h i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hi := congrFun h i
      unfold rowDiff at hi
      omega
  · intro h
    funext j
    have h0 := h j.castSucc
    have h1 := h j.succ
    unfold rowDiff
    omega

def rowSpan {m k : ℕ} (a : Fin (k+1) → Fin (m+1)) : ℕ :=
  (a (Fin.last k) : ℕ) - (a 0 : ℕ)

theorem rowSpan_cast {m k : ℕ} {a : Fin (k+1) → Fin (m+1)} (ha : Monotone a) :
    (rowSpan a : ℤ) = (a (Fin.last k) : ℤ) - (a 0 : ℤ) := by
  have h := ha (Fin.zero_le (Fin.last k))
  simp only [Fin.le_iff_val_le_val] at h
  exact Int.ofNat_sub h

theorem rowSpan_le {m k : ℕ} (a : Fin (k+1) → Fin (m+1)) : rowSpan a ≤ m := by
  unfold rowSpan
  have h := (a (Fin.last k)).isLt
  omega

theorem rowSpan_strict {m k : ℕ} {a b : Fin (k+1) → Fin (m+1)}
    (ha : Monotone a) (h : RowCompatible a b) (hne : rowDiff a ≠ rowDiff b) :
    rowSpan a < rowSpan b := by
  have hb := rowCompatible_monotone_right h
  have hl := rowCompatible_span_le h
  have he := rowCompatible_eq_diff_of_span_eq h
  have hca := rowSpan_cast ha
  have hcb := rowSpan_cast hb
  by_contra hn
  apply hne
  apply he
  omega

def translationEquiv {m k : ℕ} (a : Fin (k+1) → Fin (m+1)) (ha : Monotone a) :
    {b : Fin (k+1) → Fin (m+1) // rowDiff b = rowDiff a} ≃ Fin (m+1-rowSpan a) where
  toFun b := ⟨(b.val 0 : ℕ), by
    have hb := (rowDiff_eq_iff_translation b.val a).mp b.property (Fin.last k)
    have hspan := rowSpan_cast ha
    have hlast := (b.val (Fin.last k)).isLt
    omega⟩
  invFun t := ⟨fun i => ⟨t.val + ((a i : ℕ) - (a 0 : ℕ)), by
      have hi := ha (Fin.le_last i)
      have h0 := ha (Fin.zero_le i)
      have ht := t.isLt
      have hlast := (a (Fin.last k)).isLt
      simp only [Fin.le_iff_val_le_val] at hi h0
      unfold rowSpan at ht
      omega⟩, by
    apply (rowDiff_eq_iff_translation _ a).mpr
    intro i
    have hi := ha (Fin.zero_le i)
    simp only [Fin.le_iff_val_le_val] at hi
    simp only [Fin.val_mk, Nat.sub_self, add_zero]
    omega⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := (rowDiff_eq_iff_translation b.val a).mp b.property i
    have h0 := ha (Fin.zero_le i)
    simp only [Fin.le_iff_val_le_val] at h0
    dsimp only
    omega
  right_inv t := by
    apply Fin.ext
    simp

theorem card_translations {m k : ℕ} (a : Fin (k+1) → Fin (m+1)) (ha : Monotone a) :
    Fintype.card {b : Fin (k+1) → Fin (m+1) // rowDiff b = rowDiff a} = m+1-rowSpan a := by
  rw [Fintype.card_congr (translationEquiv a ha), Fintype.card_fin]

theorem rowEdge_eq_of_diff_eq {m k : ℕ} {a b : Fin (k+1) → Fin (m+1)}
    (h : rowDiff a = rowDiff b) : rowEdge a = rowEdge b := by
  funext c
  have he : RowCompatible a c ↔ RowCompatible b c := by
    simp only [rowCompatible_iff_abs, h]
  unfold rowEdge
  by_cases hac : RowCompatible a c
  · rw [ite_eq_left hac, ite_eq_left (he.mp hac)]
  · rw [ite_eq_right hac, ite_eq_right (mt he.mpr hac)]

theorem row_walk_eq_of_diff_eq {m k : ℕ} {a b : Fin (k+1) → Fin (m+1)}
    (h : rowDiff a = rowDiff b) (n : ℕ) : walk rowEdge n a = walk rowEdge n b := by
  cases n with
  | zero => rfl
  | succ n => simp only [walk, rowEdge_eq_of_diff_eq h]

theorem row_walk_recurrence {m k : ℕ} (a : Fin (k+1) → Fin (m+1))
    (ha : Monotone a) (n : ℕ) :
    walk rowEdge (n+1) a = (m+1-rowSpan a) * walk rowEdge n a +
      ∑ b : Fin (k+1) → Fin (m+1),
        if rowSpan a < rowSpan b then rowEdge a b * walk rowEdge n b else 0 := by
  classical
  have hp (b : Fin (k+1) → Fin (m+1)) : rowEdge a b * walk rowEdge n b =
      (if rowDiff b = rowDiff a then walk rowEdge n a else 0) +
      (if rowSpan a < rowSpan b then rowEdge a b * walk rowEdge n b else 0) := by
    by_cases he : rowDiff b = rowDiff a
    · have hab : RowCompatible a b := (rowCompatible_iff_diff_le ha).mpr (by rw [he]; simp)
      have hb := rowCompatible_monotone_right hab
      have hs : rowSpan a = rowSpan b := by
        have h1 := rowSpan_cast ha
        have h2 := rowSpan_cast hb
        have h3 := congrArg (fun f : Fin k → ℤ => ∑ j, f j) he
        rw [rowDiff_sum, rowDiff_sum] at h3
        omega
      rw [row_walk_eq_of_diff_eq he]
      simp [he, hs, rowEdge, hab]
    · by_cases hab : RowCompatible a b
      · have hs := rowSpan_strict ha hab (Ne.symm he)
        simp [he, hs]
      · simp [rowEdge, hab, he]
  rw [walk]
  rw [Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => hp b)]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
  rw [← Fintype.card_subtype, card_translations a ha]
  simp

theorem graded_recurrence_expansion {S : Type} [Fintype S] (m : ℕ)
    (grade : S → ℕ) (hgpos : ∀ a, 1 ≤ grade a) (hgle : ∀ a, grade a ≤ m+1)
    (W : S → S → ℚ) (f : S → ℕ → ℚ)
    (hf : ∀ a n, f a (n+1) = (grade a : ℚ) * f a n +
      ∑ b, if grade b < grade a then W a b * f b n else 0) :
    ∀ a, ∃ c : Fin (m+1) → ℚ,
      (∀ j, grade a < j.val+1 → c j = 0) ∧
      ∀ n, f a n = ∑ j, c j * ((j.val : ℚ)+1)^n := by
  classical
  suffices H : ∀ r, ∀ a, grade a = r → ∃ c : Fin (m+1) → ℚ,
      (∀ j, grade a < j.val+1 → c j = 0) ∧
      ∀ n, f a n = ∑ j, c j * ((j.val : ℚ)+1)^n by
    intro a
    exact H (grade a) a rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a har
    have hrpos : 1 ≤ r := har ▸ hgpos a
    have hrle : r ≤ m+1 := har ▸ hgle a
    have hc : ∀ b, ∃ c : Fin (m+1) → ℚ,
        grade b < r → (∀ j, grade b < j.val+1 → c j = 0) ∧
          ∀ n, f b n = ∑ j, c j * ((j.val : ℚ)+1)^n := by
      intro b
      by_cases hb : grade b < r
      · obtain ⟨c, hs, hf⟩ := ih (grade b) hb b rfl
        exact ⟨c, fun _ => ⟨hs, hf⟩⟩
      · exact ⟨fun _ => 0, fun h => (hb h).elim⟩
    choose cb hcb using hc
    let d : Fin (m+1) → ℚ := fun j =>
      ∑ b, if grade b < r then W a b * cb b j else 0
    have hd0 (j : Fin (m+1)) (hj : r ≤ j.val+1) : d j = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      by_cases hbr : grade b < r
      · simp only [ite_eq_left hbr, (hcb b hbr).1 j (by omega), mul_zero]
      · simp only [ite_eq_right hbr]
    let i : Fin (m+1) := ⟨r-1, by omega⟩
    have hi : i.val+1 = r := by dsimp [i]; omega
    let u : Fin (m+1) → ℚ := fun j => d j / ((j.val : ℚ)+1-(r : ℚ))
    let c : Fin (m+1) → ℚ := fun j =>
      u j + if j = i then f a 0 - ∑ j, u j else 0
    have hsum : (∑ j, c j) = f a 0 := by
      simp [c, Finset.sum_add_distrib]
    have hbalance (j : Fin (m+1)) :
        (r : ℚ)*c j + d j = ((j.val : ℚ)+1)*c j := by
      by_cases hj : j = i
      · subst j
        have hd := hd0 i (by omega)
        have hiq : (i.val : ℚ)+1 = r := by exact_mod_cast hi
        rw [hd, hiq, add_zero]
      · have hjr : j.val+1 ≠ r := by
          intro he
          apply hj
          apply Fin.ext
          omega
        have hden : (j.val : ℚ)+1-(r : ℚ) ≠ 0 := by
          apply sub_ne_zero.mpr
          intro he
          apply hjr
          exact_mod_cast he
        have hu : ((j.val : ℚ)+1-(r : ℚ))*u j = d j := by
          dsimp [u]
          field_simp
        dsimp only [c]
        rw [ite_eq_right hj, add_zero]
        nlinarith [hu]
    have hforce (n : ℕ) :
        (∑ b, if grade b < r then W a b * f b n else 0) =
          ∑ j, d j * ((j.val : ℚ)+1)^n := by
      simp only [d, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hbr : grade b < r
      · simp only [ite_eq_left hbr, (hcb b hbr).2 n, Finset.mul_sum, mul_assoc]
      · simp [hbr]
    refine ⟨c, ?_, ?_⟩
    · intro j hj
      have hj' : r ≤ j.val+1 := by omega
      have hji : j ≠ i := by intro he; subst j; omega
      simp [c, u, hd0 j hj', hji]
    · intro n
      induction n with
      | zero => simpa using hsum.symm
      | succ n ihn =>
        rw [hf, har, hforce, ihn, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        calc
          (r : ℚ) * (c j * ((j.val : ℚ)+1)^n) + d j * ((j.val : ℚ)+1)^n =
              ((r : ℚ)*c j + d j) * ((j.val : ℚ)+1)^n := by ring
          _ = (((j.val : ℚ)+1)*c j) * ((j.val : ℚ)+1)^n := by rw [hbalance]
          _ = c j * ((j.val : ℚ)+1)^(n+1) := by rw [pow_succ]; ring

abbrev IncreasingRow (m k : ℕ) :=
  {a : Fin (k+1) → Fin (m+1) // Monotone a}

theorem row_walk_recurrence_increasing {m k : ℕ} (a : IncreasingRow m k) (n : ℕ) :
    walk rowEdge (n+1) a.val = (m+1-rowSpan a.val) * walk rowEdge n a.val +
      ∑ b : IncreasingRow m k,
        if m+1-rowSpan b.val < m+1-rowSpan a.val then
          rowEdge a.val b.val * walk rowEdge n b.val else 0 := by
  classical
  rw [row_walk_recurrence a.val a.property]
  congr 1
  apply Finset.sum_congr_set {b | Monotone b}
  · intro b hb
    have hsa := rowSpan_le a.val
    have hsb := rowSpan_le b
    have he : rowSpan a.val < rowSpan b ↔ m+1-rowSpan b < m+1-rowSpan a.val := by omega
    simp only [he]
  · intro b hb
    have hncomp : ¬ RowCompatible a.val b := fun h => hb (rowCompatible_monotone_right h)
    simp [rowEdge, hncomp]

theorem increasing_row_exponential (m k : ℕ) :
    ∀ a : IncreasingRow m k, ∃ c : Fin (m+1) → ℚ,
      (∀ j, m+1-rowSpan a.val < j.val+1 → c j = 0) ∧
      ∀ n, (walk rowEdge n a.val : ℚ) = ∑ j, c j * ((j.val : ℚ)+1)^n := by
  classical
  refine graded_recurrence_expansion m (fun a : IncreasingRow m k => m+1-rowSpan a.val)
    ?_ ?_ (fun a b => (rowEdge a.val b.val : ℚ)) (fun a n => (walk rowEdge n a.val : ℚ)) ?_
  · intro a
    have h := rowSpan_le a.val
    omega
  · intro a
    omega
  · intro a n
    exact_mod_cast row_walk_recurrence_increasing a n

theorem total_row_step (m n k : ℕ) :
    (T m (n+1) k : ℚ) = ∑ b : IncreasingRow m k,
      (∑ a : Fin (k+1) → Fin (m+1), (rowEdge a b.val : ℚ)) * (walk rowEdge n b.val : ℚ) := by
  classical
  rw [T_eq_rowMirror]
  unfold rowMirror
  simp only [walk, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  apply Finset.sum_congr_set {b | Monotone b}
  · intro b hb
    rfl
  · intro b hb
    have hncomp (a : Fin (k+1) → Fin (m+1)) : ¬ RowCompatible a b :=
      fun h => hb (rowCompatible_monotone_right h)
    simp [rowEdge, hncomp]

theorem exponential_in_height (m k : ℕ) : ∃ c : Fin (m+1) → ℚ,
    ∀ n : ℕ, 1 ≤ n → (T m n k : ℚ) = ∑ j, c j * ((j.val : ℚ)+1)^n := by
  classical
  choose cb hsupport hcb using increasing_row_exponential m k
  let w (b : IncreasingRow m k) : ℚ :=
    ∑ a : Fin (k+1) → Fin (m+1), (rowEdge a b.val : ℚ)
  let d (j : Fin (m+1)) : ℚ := ∑ b : IncreasingRow m k, w b * cb b j
  refine ⟨fun j => d j / ((j.val : ℚ)+1), ?_⟩
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [total_row_step]
  change (∑ b : IncreasingRow m k, w b * (walk rowEdge r b.val : ℚ)) = _
  simp_rw [hcb, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  change d j * ((j.val : ℚ)+1)^r = d j / ((j.val : ℚ)+1) * ((j.val : ℚ)+1)^(r+1)
  have hne : (j.val : ℚ)+1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

theorem walk_eq_matrix {S : Type} [Fintype S] [DecidableEq S]
    (W : Matrix S S ℕ) (k : ℕ) :
    walk W k = (W^k).mulVec (fun _ => 1) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    rfl

def edgeMatrix (m n : ℕ) : Matrix (Column m n) (Column m n) ℕ := fun a b => edge a b

def jumpMatrix (m n : ℕ) : Matrix (Column m n) (Column m n) ℕ := fun a b => jump a b

theorem edge_eq_jump_add_one (m n : ℕ) : edgeMatrix m n = jumpMatrix m n + 1 := by
  ext a b
  change edge a b = jump a b + (if a = b then 1 else 0)
  by_cases h : a = b
  · subst b
    simp [jump, edge, compatible_refl]
  · simp [jump, h]

theorem walk_binomial (m n k : ℕ) (a : Column m n) :
    walk edge k a = ∑ r ∈ Finset.range (k+1), k.choose r * walk jump r a := by
  classical
  change walk (edgeMatrix m n) k a = _
  rw [walk_eq_matrix, edge_eq_jump_add_one,
    (Commute.one_right (jumpMatrix m n)).add_pow]
  simp only [one_pow, mul_one]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply,
    Finset.sum_mul, mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  change _ = k.choose r * walk (jumpMatrix m n) r a
  rw [walk_eq_matrix]
  simp [Matrix.mul_apply, Matrix.natCast_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_comm]

theorem jump_walk_vanish {m n : ℕ} (hn : 1 ≤ n) (r : ℕ) (a : Column m n)
    (hr : m < r + (a (Fin.last n) : ℕ)) : walk jump r a = 0 := by
  induction r generalizing a with
  | zero => have ha := (a (Fin.last n)).isLt; omega
  | succ r ih =>
    rw [walk]
    apply Finset.sum_eq_zero
    intro b hb
    by_cases heq : a = b
    · simp [jump, heq]
    by_cases h : Compatible a b
    · have hl := (compatible_eq_or_last_lt hn h).resolve_left heq
      have hv : m < r + (b (Fin.last n) : ℕ) := by
        simp only [Fin.lt_def] at hl
        omega
      rw [ih b hv, mul_zero]
    · simp [jump, heq, edge, h]

theorem walk_binomial_bounded {m n : ℕ} (hn : 1 ≤ n) (k : ℕ) (a : Column m n) :
    walk edge k a = ∑ r ∈ Finset.range (m+1), k.choose r * walk jump r a := by
  rw [walk_binomial]
  apply Finset.sum_congr_of_eq_on_inter
  · intro r hr hnot
    have hrm : m < r := by simpa using hnot
    rw [jump_walk_vanish hn r a (by omega), mul_zero]
  · intro r hr hnot
    have hrk : k < r := by simpa using hnot
    rw [Nat.choose_eq_zero_of_lt hrk, zero_mul]
  · intro r hr hr
    rfl

def chainCount (m n r : ℕ) : ℕ := ∑ a : Column m n, walk jump r a

theorem T_binomial (m n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    T m n k = ∑ r ∈ Finset.range (m+1), k.choose r * chainCount m n r := by
  rw [T_eq_mirror]
  unfold mirror
  simp_rw [walk_binomial_bounded hn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.mul_sum]
  rfl

noncomputable def widthPolynomial (m n : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range (m+1),
    C ((chainCount m n r : ℚ) / (r.factorial : ℚ)) * descPochhammer ℚ r

theorem widthPolynomial_degree (m n : ℕ) : (widthPolynomial m n).natDegree ≤ m := by
  unfold widthPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r hr
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hr)

theorem T_eq_widthPolynomial (m n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (T m n k : ℚ) = (widthPolynomial m n).eval (k : ℚ) := by
  rw [T_binomial m n hn k]
  simp only [Nat.cast_sum, Nat.cast_mul, widthPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.cast_choose_eq_descPochhammer_div ℚ]
  ring

theorem polynomial_in_width (m n : ℕ) (hn : 1 ≤ n) :
    ∃ Q : ℚ[X], Q.natDegree ≤ m ∧ ∀ k : ℕ, (T m n k : ℚ) = Q.eval (k : ℚ) :=
  ⟨widthPolynomial m n, widthPolynomial_degree m n, T_eq_widthPolynomial m n hn⟩

theorem full_result : Conj := by
  classical
  intro m
  choose c hc using exponential_in_height m
  let P : Fin (m+1) → ℚ[X] := fun j =>
    Lagrange.interpolate (Finset.range (m+1)) (fun i : ℕ => (i : ℚ)) (fun i => c i j)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) (Finset.range (m+1)) := by
    intro a ha b hb he
    dsimp only at he
    exact_mod_cast he
  have hP (j : Fin (m+1)) : (P j).natDegree ≤ m := by
    apply Polynomial.natDegree_le_of_degree_le
    have h := Lagrange.degree_interpolate_le (fun i => c i j) hinj
    simpa [P] using h
  refine ⟨P, hP, ?_⟩
  intro n k hn
  let Q : ℚ[X] := ∑ j : Fin (m+1), C (((j.val : ℚ)+1)^n) * P j
  have hQ : Q.natDegree ≤ m := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP j)
  have heq : widthPolynomial m n = Q := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range (m+1)) hinj
    · rw [Finset.card_range]
      exact (Polynomial.degree_le_of_natDegree_le (widthPolynomial_degree m n)).trans_lt
        (by norm_cast; omega)
    · rw [Finset.card_range]
      exact (Polynomial.degree_le_of_natDegree_le hQ).trans_lt (by norm_cast; omega)
    · intro i hi
      rw [← T_eq_widthPolynomial m n hn i, hc i n hn]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      apply Finset.sum_congr rfl
      intro j hj
      have hp : (P j).eval (i : ℚ) = c i j :=
        Lagrange.eval_interpolate_at_node (fun i => c i j) hinj hi
      rw [hp]
      ring
  rw [T_eq_widthPolynomial m n hn k, heq]
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end HardinDiffSum
