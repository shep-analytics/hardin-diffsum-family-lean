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

/-- One column, with rows in their original order. -/
abbrev Column (m n : ℕ) := Fin (n+1) → Fin (m+1)

/-- The two constraints at a pair of consecutive columns. -/
def Compatible {m n : ℕ} (a b : Column m n) : Prop :=
  ∀ i : Fin n,
    (b i.castSucc : ℤ) - (a i.castSucc : ℤ) ≤
      (b i.succ : ℤ) - (a i.succ : ℤ) ∧
    (a i.succ : ℤ) + (a i.castSucc : ℤ) ≤
      (b i.succ : ℤ) + (b i.castSucc : ℤ)

def edge {m n : ℕ} (a b : Column m n) : ℕ :=
  @ite ℕ (Compatible a b) (by unfold Compatible; infer_instance) 1 0

-- The local predicate has an ordinary finite decision procedure.

theorem valid_iff_columns (m n k : ℕ)
    (x : Fin (n+1) → Fin (k+1) → Fin (m+1)) :
    Valid m n k x ↔ ∀ j : Fin k, Compatible (fun i => x i j.castSucc) (fun i => x i j.succ) := by
  unfold Valid Compatible
  constructor
  · rintro ⟨hA, hB⟩ j i
    exact ⟨hA i j, hB i j⟩
  · intro h
    exact ⟨fun i j => (h j i).1, fun i j => (h j i).2⟩

/-- Number of walks of length k starting at a specified state. -/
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

/-- A recursive column-transfer mirror of the original count. -/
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

/-- Relabeling states preserves the transfer recursion. -/
theorem walk_equiv {S U : Type} [Fintype S] [Fintype U]
    (e : S ≃ U) (W : U → U → ℕ) (k : ℕ) (a : S) :
    walk (fun a b => W (e a) (e b)) k a = walk W k (e a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [walk, ih]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Numerical column labels use base-(m+1) digits, bottom digit first. -/
def encodedEdge (m n : ℕ) (a b : Fin ((m+1)^(n+1))) : ℕ :=
  edge (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)

def encodedMirror (m n k : ℕ) : ℕ :=
  ∑ a : Fin ((m+1)^(n+1)), walk (encodedEdge m n) k a

theorem mirror_eq_encodedMirror (m n k : ℕ) : mirror m n k = encodedMirror m n k := by
  unfold mirror encodedMirror
  symm
  apply Fintype.sum_equiv (finFunctionFinEquiv.symm : Fin ((m+1)^(n+1)) ≃ Column m n)
  intro a
  exact walk_equiv finFunctionFinEquiv.symm edge k a

theorem T_eq_encodedMirror (m n k : ℕ) : T m n k = encodedMirror m n k :=
  (T_eq_mirror m n k).trans (mirror_eq_encodedMirror m n k)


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

theorem binary_no_two_changes {n : ℕ} (hn : 1 ≤ n)
    {a b c : Column 1 n} (hab : Compatible a b) (hbc : Compatible b c) :
    a = b ∨ b = c := by
  rcases compatible_eq_or_last_lt hn hab with h | h
  · exact Or.inl h
  rcases compatible_eq_or_last_lt hn hbc with h' | h'
  · exact Or.inr h'
  have ha := (a (Fin.last n)).isLt
  have hc := (c (Fin.last n)).isLt
  simp only [Fin.lt_def] at h h'
  omega

def jump {m n : ℕ} (a b : Column m n) : ℕ :=
  if a = b then 0 else edge a b

def jumpDegree {m n : ℕ} (a : Column m n) : ℕ := ∑ b, jump a b

theorem walk_terminal {m n : ℕ} {a : Column m n}
    (ha : ∀ b, Compatible a b → a = b) (k : ℕ) : walk edge k a = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk, Finset.sum_eq_single a]
    · simp [edge, compatible_refl, ih]
    · intro b hb hba
      have h : ¬ Compatible a b := fun hab => hba (ha b hab).symm
      simp [edge, h]
    · simp

theorem binary_walk_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (a : Column 1 n) :
    walk edge (k+1) a = walk edge k a + jumpDegree a := by
  classical
  have he (b : Column 1 n) : edge a b * walk edge k b =
      (if b = a then walk edge k a else 0) + jump a b := by
    by_cases heq : b = a
    · subst b
      simp [edge, compatible_refl, jump]
    by_cases hab : Compatible a b
    · have ht : ∀ c, Compatible b c → b = c := by
        intro c hbc
        exact (binary_no_two_changes hn hab hbc).resolve_left (Ne.symm heq)
      rw [walk_terminal ht]
      simp [jump, heq, Ne.symm heq]
    · simp [edge, hab, jump, heq, Ne.symm heq]
  simp only [walk, he, Finset.sum_add_distrib, jumpDegree]
  simp

theorem binary_walk_linear {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (a : Column 1 n) :
    walk edge k a = 1 + k * jumpDegree a := by
  induction k with
  | zero => simp [walk]
  | succ k ih => rw [binary_walk_succ hn, ih]; ring

theorem binary_T_linear {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    T 1 n k = 2^(n+1) + k * ∑ a : Column 1 n, jumpDegree a := by
  rw [T_eq_mirror]
  unfold mirror
  simp_rw [binary_walk_linear hn]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- The same two local constraints, transferring between rows. -/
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

def rowEncodedEdge (m k : ℕ) (a b : Fin ((m+1)^(k+1))) : ℕ :=
  rowEdge (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)

theorem T_eq_rowEncodedMirror (m n k : ℕ) :
    T m n k = ∑ a : Fin ((m+1)^(k+1)), walk (rowEncodedEdge m k) n a := by
  rw [T_eq_rowMirror]
  unfold rowMirror
  symm
  apply Fintype.sum_equiv (finFunctionFinEquiv.symm :
    Fin ((m+1)^(k+1)) ≃ (Fin (k+1) → Fin (m+1)))
  intro a
  exact walk_equiv finFunctionFinEquiv.symm rowEdge n a

theorem binary_row_matrix : rowEncodedEdge 1 1 =
    ![![1,0,1,1], ![0,0,1,0], ![0,0,1,0], ![1,0,1,1]] := by
  funext a b
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem binary_row_step (q : ℕ) (a : Fin 4) :
    (∑ b, rowEncodedEdge 1 1 a b * ![q,1,1,q] b) =
      ![2*q+1,1,1,2*q+1] a := by
  rw [binary_row_matrix]
  fin_cases a <;> simp [Fin.sum_univ_succ] <;> omega

theorem binary_row_walk (n : ℕ) :
    walk (rowEncodedEdge 1 1) (n+1) = ![2^(n+2)-1,1,1,2^(n+2)-1] := by
  induction n with
  | zero =>
    funext a
    fin_cases a <;> decide +kernel
  | succ n ih =>
    funext a
    rw [walk, ih, binary_row_step]
    have hp : 1 ≤ 2^(n+2) := Nat.one_le_pow _ _ (by omega)
    have he : 2*(2^(n+2)-1)+1 = 2^(n+1+2)-1 := by
      rw [show 2^(n+1+2) = 2^(n+2)*2 from pow_succ 2 (n+2)]
      omega
    simp only [he]

theorem T_one_width_one (n : ℕ) (hn : 1 ≤ n) : T 1 n 1 = 2^(n+2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [T_eq_rowEncodedMirror, binary_row_walk]
  change (∑ a : Fin 4, ![2^(r+2)-1,1,1,2^(r+2)-1] a) = 2^(r+1+2)
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  have hp : 1 ≤ 2^(r+2) := Nat.one_le_pow _ _ (by omega)
  rw [show 2^(r+1+2) = 2^(r+2)*2 from pow_succ 2 (r+2)]
  omega

theorem binary_jump_sum (n : ℕ) (hn : 1 ≤ n) :
    (∑ a : Column 1 n, jumpDegree a) = 2^(n+1) := by
  have h := binary_T_linear hn 1
  rw [T_one_width_one n hn] at h
  rw [show 2^(n+2) = 2^(n+1)*2 from pow_succ 2 (n+1)] at h
  omega

theorem T_one_closed (n k : ℕ) (hn : 1 ≤ n) : T 1 n k = 2*(k+1)*2^n := by
  rw [binary_T_linear hn, binary_jump_sum n hn, pow_succ]
  ring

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

/-- Number of strictly changing column paths of a specified length. -/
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

/-- Explicit width polynomial, in the falling-factorial basis. -/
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

theorem T_zero_m (n k : ℕ) : T 0 n k = 1 := by
  have hv : ∀ x, Valid 0 n k x := by
    intro x
    have hx : ∀ i j, x i j = 0 := fun i j => Fin.ext (by omega)
    simp [Valid, hx]
  simp [T, hv]

theorem T_k_zero (m n : ℕ) : T m n 0 = (m+1)^(n+1) := by
  have hv : ∀ x, Valid m n 0 x := by intro x; simp [Valid, Fin.forall_fin_zero]
  simp [T, hv]

theorem T_n_zero (m k : ℕ) : T m 0 k = (m+1)^(k+1) := by
  have hv : ∀ x, Valid m 0 k x := by intro x; simp [Valid, Fin.forall_fin_zero]
  simp [T, hv]

theorem conj_m0 : ∃ P : Fin (0 + 1) → ℚ[X], (∀ j, (P j).natDegree ≤ 0) ∧
    ∀ n k : ℕ, 1 ≤ n →
      (T 0 n k : ℚ) = ∑ j : Fin (0 + 1), (P j).eval (k : ℚ) * (((j : ℕ) : ℚ) + 1) ^ n := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · simp
  · intro n k hn
    simp [T_zero_m]


theorem weighted_walk_succ {S : Type} [Fintype S] (W : S → S → ℕ)
    (v : S → ℚ) (n : ℕ) :
    (∑ a, v a * (walk W (n+1) a : ℚ)) =
      ∑ b, (∑ a, v a * (W a b : ℚ)) * (walk W n b : ℚ) := by
  simp only [walk, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem weighted_walk_eigen {S : Type} [Fintype S] (W : S → S → ℕ)
    (v : S → ℚ) (lam : ℚ)
    (he : ∀ b, (∑ a, v a * (W a b : ℚ)) = lam * v b) (n : ℕ) :
    (∑ a, v a * (walk W n a : ℚ)) = lam^n * ∑ a, v a := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [weighted_walk_succ]
    simp_rw [he, mul_assoc]
    rw [← Finset.mul_sum, ih, pow_succ]
    ring

theorem walk_total_spectral {S J : Type} [Fintype S] [Fintype J]
    (W : S → S → ℕ) (v : J → S → ℚ) (lam : J → ℚ)
    (he : ∀ j b, (∑ a, v j a * (W a b : ℚ)) = lam j * v j b)
    (hd : ∀ b, (∑ a, (W a b : ℚ)) = ∑ j, lam j * v j b)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ a, (walk W n a : ℚ)) = ∑ j, (∑ a, v j a) * lam j ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := weighted_walk_succ W (fun _ => 1) r
  simp only [one_mul] at h
  rw [h]
  simp_rw [hd, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, weighted_walk_eigen W (v j) (lam j) (he j), pow_succ]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

def spectrum_two_1 : Fin 3 → Fin 9 → ℚ := ![![0, 0, 0, 0, 0, 0, (-1/2), 0, 0],
  ![0, 0, 0, -1, 0, 0, -2, -1, 0],
  ![1, 0, 0, 3, 1, 0, (9/2), 3, 1]]
theorem spectrum_two_1_eigen (j : Fin 3) (b : Fin 9) :
    (∑ a, spectrum_two_1 j a * (rowEncodedEdge 2 1 a b : ℚ)) =
      ((j : ℕ)+1 : ℚ) * spectrum_two_1 j b := by
  fin_cases j <;> fin_cases b <;> decide +kernel

theorem spectrum_two_1_decomp (b : Fin 9) :
    (∑ a, (rowEncodedEdge 2 1 a b : ℚ)) =
      ∑ j : Fin 3, ((j : ℕ)+1 : ℚ) * spectrum_two_1 j b := by
  fin_cases b <;> decide +kernel

theorem spectrum_two_1_sums (j : Fin 3) :
    (∑ a, spectrum_two_1 j a) = ![(-1/2), -4, (27/2)] j := by
  fin_cases j <;> decide +kernel

theorem T_two_width_1 (n : ℕ) (hn : 1 ≤ n) :
    (T 2 n 1 : ℚ) = (-1/2) + (-4) * 2^n + (27/2) * 3^n := by
  rw [T_eq_rowEncodedMirror, Nat.cast_sum]
  rw [walk_total_spectral (rowEncodedEdge 2 1) spectrum_two_1
    (fun j : Fin 3 => ((j : ℕ)+1 : ℚ)) spectrum_two_1_eigen spectrum_two_1_decomp n hn]
  have hs := congrArg (fun c : Fin 3 → ℚ => ∑ j : Fin 3, c j * ((j : ℕ)+1 : ℚ)^n)
    (funext spectrum_two_1_sums)
  exact hs.trans (by norm_num [Fin.sum_univ_succ]; ring)

def spectrum_two_2 : Fin 3 → Fin 27 → ℚ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, (5/2), 0, 0, (-1/2), 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, -2, 0, 0, -4, -1, 0, -2, -1, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 1, 0, 0, 0, 0, (9/2), 0, 0, (15/2), 3, 0, (9/2), 3, 1]]
theorem spectrum_two_2_eigen (j : Fin 3) (b : Fin 27) :
    (∑ a, spectrum_two_2 j a * (rowEncodedEdge 2 2 a b : ℚ)) =
      ((j : ℕ)+1 : ℚ) * spectrum_two_2 j b := by
  fin_cases j <;> fin_cases b <;> decide +kernel

theorem spectrum_two_2_decomp (b : Fin 27) :
    (∑ a, (rowEncodedEdge 2 2 a b : ℚ)) =
      ∑ j : Fin 3, ((j : ℕ)+1 : ℚ) * spectrum_two_2 j b := by
  fin_cases b <;> decide +kernel

theorem spectrum_two_2_sums (j : Fin 3) :
    (∑ a, spectrum_two_2 j a) = ![(3/2), -12, (63/2)] j := by
  fin_cases j <;> decide +kernel

theorem T_two_width_2 (n : ℕ) (hn : 1 ≤ n) :
    (T 2 n 2 : ℚ) = (3/2) + (-12) * 2^n + (63/2) * 3^n := by
  rw [T_eq_rowEncodedMirror, Nat.cast_sum]
  rw [walk_total_spectral (rowEncodedEdge 2 2) spectrum_two_2
    (fun j : Fin 3 => ((j : ℕ)+1 : ℚ)) spectrum_two_2_eigen spectrum_two_2_decomp n hn]
  have hs := congrArg (fun c : Fin 3 → ℚ => ∑ j : Fin 3, c j * ((j : ℕ)+1 : ℚ)^n)
    (funext spectrum_two_2_sums)
  exact hs.trans (by norm_num [Fin.sum_univ_succ]; ring)

theorem T_two_closed (n k : ℕ) (hn : 1 ≤ n) :
    (T 2 n k : ℚ) =
      (k : ℚ)*(5*k-7)/4 - 2*k*(k+1)*2^n + 3*(k+1)*(5*k+4)/4*3^n := by
  have hk := congrArg (fun z : ℕ => (z : ℚ)) (T_binomial 2 n hn k)
  have h0 : (T 2 n 0 : ℚ) = (chainCount 2 n 0 : ℚ) := by
    exact_mod_cast (by simpa [Finset.sum_range_succ] using T_binomial 2 n hn 0)
  have h1 : (T 2 n 1 : ℚ) = (chainCount 2 n 0 : ℚ) + chainCount 2 n 1 := by
    exact_mod_cast (by simpa [Finset.sum_range_succ] using T_binomial 2 n hn 1)
  have h2 : (T 2 n 2 : ℚ) = (chainCount 2 n 0 : ℚ) + 2*chainCount 2 n 1 + chainCount 2 n 2 := by
    exact_mod_cast (by simpa [Finset.sum_range_succ] using T_binomial 2 n hn 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_add, Nat.cast_mul,
    Nat.cast_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, zero_add,
    one_mul, Nat.cast_choose_two] at hk
  rw [T_k_zero] at h0
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ] at h0
  rw [T_two_width_1 n hn] at h1
  rw [T_two_width_2 n hn] at h2
  linear_combination hk - ((k:ℚ)-1)*((k:ℚ)-2)/2*h0 -
    (k:ℚ)*(2-(k:ℚ))*h1 - (k:ℚ)*((k:ℚ)-1)/2*h2

theorem conj_m2 : ∃ P : Fin (2 + 1) → ℚ[X], (∀ j, (P j).natDegree ≤ 2) ∧
    ∀ n k : ℕ, 1 ≤ n →
      (T 2 n k : ℚ) = ∑ j : Fin (2 + 1), (P j).eval (k : ℚ) * (((j : ℕ) : ℚ) + 1) ^ n := by
  refine ⟨![C (5/4) * X^2 - C (7/4) * X,
    - C 2 * X * (X+1),
    C (15/4) * X^2 + C (27/4) * X + C 3], ?_, ?_⟩
  · intro j
    fin_cases j
    · change (C (5/4) * X^2 - C (7/4) * X : ℚ[X]).natDegree ≤ 2
      compute_degree!
    · change (- C 2 * X * (X+1) : ℚ[X]).natDegree ≤ 2
      compute_degree!
    · change (C (15/4) * X^2 + C (27/4) * X + C 3 : ℚ[X]).natDegree ≤ 2
      compute_degree!
  · intro n k hn
    rw [T_two_closed n k hn]
    norm_num [Fin.sum_univ_succ, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg]
    ring

end HardinDiffSum
