/-!
  Pure-Init Lean 4.36.0 formalization of:
  1. Weight-monoid impossibility for 3-block combined-minor profiles against `w(H^{(p)})`
     (`p ≥ 2`, `n1 ≥ p+1`, `n2 ≥ p+2`, `n3 ≥ p`).
  2. Weight-monoid impossibility for the faithful source generator family
     `{M_r, N_d, R_h, L_{r,d}, A, B, C}` of Sevostyanova's Conjecture 3.7 (`Hyp-small`)
     in arXiv:1203.4899v2 against:
     - `w(H^{(p)})` (`p ≥ 3`, `n1 ≥ p+1`, `n2 ≥ p+2`, `n3 ≥ p`), and
     - `w(det((AB)_{bot(p)}^{left(p)}))` (`p ≥ 3`, `n1 ≥ p`, `n2 ≥ p+1`, `n3 ≥ p`,
       including `det(AB)` at `(3, 4, 3)`).
  3. Scalar nonpositive-sum-zero helper used in trailing-block elimination.
  4. Exact `Int` determinant witness (`p = 2`) and universal `p = 2` boundary factorization
     identity over `Int` (15 variables).
  5. Faithful `HypProfile` weight match for `B_{4,6}^8` at `(3, 4, 2)` (weight equality only;
     the signed polynomial identity `H^{(2)}_{3,4,2} = -B_{4,6}^8` is proved separately).
  6. Arithmetic formal-weight coincidence at `(4, 5, 3)` under a relaxed non-polynomial model.

  No Mathlib, no `sorry`, no `admit`, no `native_decide`, standard axioms only.
-/

namespace SevostyanovaDisproof

/-- Indicator of a bottom interval of size `a` in a block of size `n` (0-indexed). -/
def botInd (n a i : Nat) : Int :=
  if n - a ≤ i ∧ i < n then 1 else 0

/-- Indicator of a left interval of size `d` in a block of size `n` (0-indexed). -/
def leftInd (d i : Nat) : Int :=
  if i < d then 1 else 0

/-- Weight contribution on block 1 (`0 ≤ i < n1`) of a combined-minor profile. -/
def wB1 (n1 a i : Nat) : Int := botInd n1 a i

/-- Weight contribution on block 2 (`0 ≤ j < n2`) of a combined-minor profile. -/
def wB2 (n2 b c j : Nat) : Int := botInd n2 c j - leftInd b j

/-- Weight contribution on block 3 (`0 ≤ k < n3`) of a combined-minor profile. -/
def wB3 (d k : Nat) : Int := -leftInd d k

/-- Target weight of `H^{(p)}_{n1, n2, n3}` on block 1 (negative-character grading). -/
def targetB1 (n1 p i : Nat) : Int :=
  botInd n1 (p + 1) i + botInd n1 (p - 1) i

/-- Target weight of `H^{(p)}_{n1, n2, n3}` on block 2. -/
def targetB2 (p j : Nat) : Int :=
  -leftInd p j

/-- Target weight of `H^{(p)}_{n1, n2, n3}` on block 3. -/
def targetB3 (p k : Nat) : Int :=
  -leftInd p k

/-- Target weight of `D_p = det((AB)_{bot(p)}^{left(p)})` on block 1. -/
def targetDB1 (n1 p i : Nat) : Int :=
  botInd n1 p i

/-- Target weight of `D_p = det((AB)_{bot(p)}^{left(p)})` on block 2. -/
def targetDB2 (_j : Nat) : Int := 0

/-- Target weight of `D_p = det((AB)_{bot(p)}^{left(p)})` on block 3. -/
def targetDB3 (p k : Nat) : Int :=
  -leftInd p k

/-- A valid 3-block combined-minor effective weight profile `(a, b, c, d)`. -/
structure CMProfile (n1 n2 n3 : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  ha : a ≤ n1
  hb : b ≤ n2
  hc : c ≤ n2
  hd : d ≤ n3
  sq : a + c = b + d
  hba : b ≤ a
  hcd : c ≤ d

def sumList {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumList f xs

theorem sumList_nonneg {α : Type} {f : α → Int} {xs : List α}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumList f xs := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList]
    have hx : 0 ≤ f x := h x (List.Mem.head xs)
    have hxs : 0 ≤ sumList f xs := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

theorem sumList_eq_zero_of_nonneg {α : Type} {f : α → Int} {xs : List α}
    (h : ∀ x ∈ xs, 0 ≤ f x) (hz : sumList f xs = 0) :
    ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    simp only [sumList] at hz
    have hx : 0 ≤ f x := h x (List.Mem.head xs)
    have hxs : 0 ≤ sumList f xs := sumList_nonneg (fun y hy => h y (List.Mem.tail x hy))
    have hfx : f x = 0 := by omega
    have hz' : sumList f xs = 0 := by omega
    intro y hy
    cases hy with
    | head => exact hfx
    | tail _ hy' => exact ih (fun z hz => h z (List.Mem.tail x hz)) hz' y hy'

theorem sumList_neg {α : Type} (f : α → Int) (xs : List α) :
    sumList (fun x => -f x) xs = -sumList f xs := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

theorem sumList_split_sub {α : Type} (f g : α → Int) (xs : List α) :
    sumList (fun x => f x - g x) xs = sumList f xs - sumList g xs := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

theorem sumList_le_of_le {α : Type} {f g : α → Int} {xs : List α}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumList f xs ≤ sumList g xs := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList]
    have hx := h x (List.Mem.head xs)
    have hxs := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

/-- Scalar helper: if every term in a finite list of integers is nonpositive and their
    sum is zero, then every term is zero. (Used in the paper's reverse induction over
    trailing parabolic blocks, and on block 3 below.) -/
theorem nonpos_sum_zero_eq_zero {α : Type} {f : α → Int} {xs : List α}
    (hnp : ∀ x ∈ xs, f x ≤ 0) (hz : sumList f xs = 0) :
    ∀ x ∈ xs, f x = 0 := by
  have hnn : ∀ x ∈ xs, 0 ≤ -f x := fun x hx => by have := hnp x hx; omega
  have hsum : sumList (fun x => -f x) xs = 0 := by
    rw [sumList_neg, hz]; omega
  intro x hx
  have := sumList_eq_zero_of_nonneg hnn hsum x hx
  omega

theorem botInd_nonneg (n a i : Nat) : 0 ≤ botInd n a i := by
  unfold botInd; split <;> omega

theorem leftInd_nonneg (d i : Nat) : 0 ≤ leftInd d i := by
  unfold leftInd; split <;> omega

theorem botInd_zero_iff_lt {n a k : Nat} (ha : a ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    botInd n a (n - k) = 0 ↔ a < k := by
  unfold botInd
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _; omega

/-- Main Theorem 1 (combinatorial core for Conjecture 5.4, all `p ≥ 2`,
    `n1 ≥ p+1`, `n2 ≥ p+2`, `n3 ≥ p`): no finite list of valid `CMProfile` records
    has summed weight equal to `w(H^{(p)}_{n1, n2, n3})`. -/
theorem disproof_conjecture_main_all_p
    (n1 n2 n3 p : Nat)
    (hp : 2 ≤ p) (hn1 : p + 1 ≤ n1) (hn2 : p + 2 ≤ n2) (hn3 : p ≤ n3)
    (fs : List (CMProfile n1 n2 n3))
    (hB1 : ∀ i, i < n1 → sumList (fun f => wB1 n1 f.a i) fs = targetB1 n1 p i)
    (hB2 : ∀ j, j < n2 → sumList (fun f => wB2 n2 f.b f.c j) fs = targetB2 p j)
    (hB3 : ∀ k, k < n3 → sumList (fun f => wB3 f.d k) fs = targetB3 p k) :
    False := by
  have ha_le : ∀ f ∈ fs, f.a ≤ p + 1 := by
    intro f hf
    by_cases hgt : p + 2 ≤ n1
    · have hz := hB1 (n1 - (p + 2)) (by omega)
      have ht : targetB1 n1 p (n1 - (p + 2)) = 0 := by
        unfold targetB1 botInd; split <;> split <;> omega
      rw [ht] at hz
      have h0 := sumList_eq_zero_of_nonneg (fun g _ => botInd_nonneg n1 g.a (n1 - (p + 2))) hz f hf
      have := (botInd_zero_iff_lt f.ha (by omega) hgt).mp h0
      omega
    · have := f.ha; omega
  have hc_zero : ∀ f ∈ fs, f.c = 0 := by
    have hj := hB2 (n2 - 1) (by omega)
    have ht : targetB2 p (n2 - 1) = 0 := by unfold targetB2 leftInd; split <;> omega
    rw [ht] at hj
    have heq : ∀ xs : List (CMProfile n1 n2 n3),
        (∀ f ∈ xs, f.a ≤ p + 1) →
        sumList (fun f => wB2 n2 f.b f.c (n2 - 1)) xs =
        sumList (fun f => botInd n2 f.c (n2 - 1)) xs := by
      intro xs hxs
      induction xs with
      | nil => simp [sumList]
      | cons x xs ih =>
        simp only [sumList]
        have hxb : x.b ≤ p + 1 := Nat.le_trans x.hba (hxs x (List.Mem.head xs))
        have hlz : leftInd x.b (n2 - 1) = 0 := by unfold leftInd; split <;> omega
        have hw : wB2 n2 x.b x.c (n2 - 1) = botInd n2 x.c (n2 - 1) := by
          unfold wB2; rw [hlz]; omega
        rw [hw, ih (fun y hy => hxs y (List.Mem.tail x hy))]
    rw [heq fs ha_le] at hj
    intro f hf
    have h0 := sumList_eq_zero_of_nonneg (fun g _ => botInd_nonneg n2 g.c (n2 - 1)) hj f hf
    have := (botInd_zero_iff_lt f.hc (by omega) (by omega)).mp h0
    omega
  have hsum_b0 : sumList (fun f => leftInd f.b 0) fs = 1 := by
    have hj0 := hB2 0 (by omega)
    have ht0 : targetB2 p 0 = -1 := by unfold targetB2 leftInd; split <;> omega
    rw [ht0] at hj0
    have heq : ∀ xs : List (CMProfile n1 n2 n3),
        (∀ f ∈ xs, f.c = 0) →
        sumList (fun f => wB2 n2 f.b f.c 0) xs = -sumList (fun f => leftInd f.b 0) xs := by
      intro xs hxs
      induction xs with
      | nil => simp [sumList]
      | cons x xs ih =>
        simp only [sumList]
        have hxc := hxs x (List.Mem.head xs)
        have hbz : botInd n2 x.c 0 = 0 := by unfold botInd; rw [hxc]; split <;> omega
        have hw : wB2 n2 x.b x.c 0 = -leftInd x.b 0 := by unfold wB2; rw [hbz]; omega
        rw [hw, ih (fun y hy => hxs y (List.Mem.tail x hy))]; omega
    rw [heq fs hc_zero] at hj0
    omega
  have hsum_a_pm1 : sumList (fun f => botInd n1 f.a (n1 - (p - 1))) fs = 2 := by
    have hi := hB1 (n1 - (p - 1)) (by omega)
    have ht : targetB1 n1 p (n1 - (p - 1)) = 2 := by
      unfold targetB1 botInd; split <;> split <;> omega
    rw [ht] at hi
    exact hi
  have hd_le : ∀ f ∈ fs, f.d ≤ p := by
    intro f hf
    by_cases hgt : p < n3
    · have hz := hB3 p hgt
      have ht : targetB3 p p = 0 := by unfold targetB3 leftInd; split <;> omega
      rw [ht] at hz
      unfold wB3 at hz
      rw [sumList_neg] at hz
      have hsum0 : sumList (fun g => leftInd g.d p) fs = 0 := by omega
      have h0 := sumList_eq_zero_of_nonneg (fun g _ => leftInd_nonneg g.d p) hsum0 f hf
      unfold leftInd at h0; split at h0
      · cases h0
      · omega
    · have := f.hd; omega
  have hd_ne_pm1 : ∀ f ∈ fs, f.d ≠ p - 1 := by
    have hk1 := hB3 (p - 2) (by omega)
    have hk2 := hB3 (p - 1) (by omega)
    have ht1 : targetB3 p (p - 2) = -1 := by unfold targetB3 leftInd; split <;> omega
    have ht2 : targetB3 p (p - 1) = -1 := by unfold targetB3 leftInd; split <;> omega
    rw [ht1] at hk1; rw [ht2] at hk2
    unfold wB3 at hk1 hk2
    rw [sumList_neg] at hk1 hk2
    have hdiff : sumList (fun g => leftInd g.d (p - 2) - leftInd g.d (p - 1)) fs = 0 := by
      rw [sumList_split_sub]; omega
    have hnn : ∀ g ∈ fs, 0 ≤ leftInd g.d (p - 2) - leftInd g.d (p - 1) := fun g _ => by
      unfold leftInd; split <;> split <;> omega
    intro f hf
    have h0 := sumList_eq_zero_of_nonneg hnn hdiff f hf
    unfold leftInd at h0; split at h0 <;> split at h0 <;> omega
  have ha_ne_p : ∀ f ∈ fs, f.a ≠ p := by
    have hi1 := hB1 (n1 - p) (by omega)
    have hi2 := hB1 (n1 - (p + 1)) (by omega)
    have ht1 : targetB1 n1 p (n1 - p) = 1 := by unfold targetB1 botInd; split <;> split <;> omega
    have ht2 : targetB1 n1 p (n1 - (p + 1)) = 1 := by unfold targetB1 botInd; split <;> split <;> omega
    rw [ht1] at hi1; rw [ht2] at hi2
    have hdiff : sumList (fun g => botInd n1 g.a (n1 - p) - botInd n1 g.a (n1 - (p + 1))) fs = 0 := by
      unfold wB1 at hi1 hi2
      rw [sumList_split_sub, hi1, hi2]; omega
    have hnn : ∀ g ∈ fs, 0 ≤ botInd n1 g.a (n1 - p) - botInd n1 g.a (n1 - (p + 1)) := fun g _ => by
      unfold botInd; split <;> split <;> omega
    intro f hf
    have h0 := sumList_eq_zero_of_nonneg hnn hdiff f hf
    have hga := f.ha
    unfold botInd at h0; split at h0 <;> split at h0 <;> omega
  have hpoint : ∀ f ∈ fs, botInd n1 f.a (n1 - (p - 1)) ≤ leftInd f.b 0 := by
    intro f hf
    have h1 : f.a ≤ p + 1 := ha_le f hf
    have h2 : f.a ≠ p := ha_ne_p f hf
    have h3 : f.d ≤ p := hd_le f hf
    have h4 : f.d ≠ p - 1 := hd_ne_pm1 f hf
    have h5 : f.a = f.b + f.d := by have := f.sq; have := hc_zero f hf; omega
    have h6 : f.a ≤ n1 := f.ha
    unfold botInd leftInd
    split <;> split <;> omega
  have hle := sumList_le_of_le hpoint
  omega

/-- Generator tags for the faithful source family of Sevostyanova's Conjecture 3.7
    (`arXiv:1203.4899v2`), including the extra cross-block base minors `R_h` arising
    under the ordinary positive-root comparison when `n1 > n2` and `n3 > n2`. -/
inductive HypTag where
  | M | N | R | L | A | B | C
  deriving DecidableEq, Repr

/-- Faithful weight profile of a Conjecture 3.7 generator in a 3-block parabolic `(n1, n2, n3)`.
    Local 1-based indices: `r < s` for intermediate-block rows, `i < j` for third-block columns.
    - `M`: adjacent-block flag minor `M_r` (`1 ≤ r ≤ min(n1, n2)`).
    - `N`: adjacent-block flag minor `N_i` (`1 ≤ i ≤ min(n2, n3)`).
    - `R`: cross-block base minor `R_r` (`1 ≤ r`, `n2 + r ≤ n1`, `n2 + r ≤ n3`).
    - `L`: triangular expanded-base entry `L_{r,i}` (`r + i ≤ n2 + 1`, covering both `Φ` and `M_r N_i`).
    - `A`: Eq. (5) with `s = r + 1`, arbitrary `i < j`, denominator `M_r`, `s + j ≤ n2 + 1`.
    - `B`: Eq. (6) with arbitrary `r < s`, `j = i + 1`, denominator `N_i`, `s + j ≤ n2 + 1`.
    - `C`: Eq. (7) with `s = r + 1`, `j = i + 1`, denominators `M_r N_i`, `s + j ≤ n2 + 1`. -/
structure HypProfile (n1 n2 n3 : Nat) where
  tag : HypTag
  r : Nat
  s : Nat
  i : Nat
  j : Nat
  valid : match tag with
    | .M => 1 ≤ r ∧ r ≤ n1 ∧ r ≤ n2
    | .N => 1 ≤ i ∧ i ≤ n2 ∧ i ≤ n3
    | .R => 1 ≤ r ∧ n2 + r ≤ n1 ∧ n2 + r ≤ n3
    | .L => 1 ≤ r ∧ r ≤ n1 ∧ 1 ≤ i ∧ i ≤ n3 ∧ r + i ≤ n2 + 1
    | .A => 1 ≤ r ∧ s = r + 1 ∧ s ≤ n1 ∧ 1 ≤ i ∧ i < j ∧ j ≤ n3 ∧ s + j ≤ n2 + 1
    | .B => 1 ≤ r ∧ r < s ∧ s ≤ n1 ∧ 1 ≤ i ∧ j = i + 1 ∧ j ≤ n3 ∧ s + j ≤ n2 + 1
    | .C => 1 ≤ r ∧ s = r + 1 ∧ s ≤ n1 ∧ 1 ≤ i ∧ j = i + 1 ∧ j ≤ n3 ∧ s + j ≤ n2 + 1

def hypB1 {n1 n2 n3 : Nat} (g : HypProfile n1 n2 n3) (idx : Nat) : Int :=
  match g.tag with
  | .M => botInd n1 g.r idx
  | .N => 0
  | .R => botInd n1 (n2 + g.r) idx
  | .L => botInd n1 g.r idx
  | .A => botInd n1 g.s idx
  | .B => botInd n1 g.r idx + botInd n1 g.s idx
  | .C => botInd n1 g.s idx

def hypB2 {n1 n2 n3 : Nat} (g : HypProfile n1 n2 n3) (idx : Nat) : Int :=
  match g.tag with
  | .M => -leftInd g.r idx
  | .N => botInd n2 g.i idx
  | .R => 0
  | .L => botInd n2 (g.i - 1) idx - leftInd (g.r - 1) idx
  | .A => botInd n2 (g.i - 1) idx + botInd n2 (g.j - 1) idx - leftInd (g.s - 2) idx
  | .B => botInd n2 (g.i - 1) idx - leftInd (g.r - 1) idx - leftInd (g.s - 1) idx
  | .C => botInd n2 (g.i - 1) idx - leftInd (g.s - 2) idx

def hypB3 {n1 n2 n3 : Nat} (g : HypProfile n1 n2 n3) (idx : Nat) : Int :=
  match g.tag with
  | .M => 0
  | .N => -leftInd g.i idx
  | .R => -leftInd (n2 + g.r) idx
  | .L => -leftInd g.i idx
  | .A => -leftInd g.i idx - leftInd g.j idx
  | .B => -leftInd (g.i + 1) idx
  | .C => -leftInd (g.i + 1) idx

theorem hypB1_nonneg {n1 n2 n3 : Nat} (g : HypProfile n1 n2 n3) (idx : Nat) :
    0 ≤ hypB1 g idx := by
  cases htag : g.tag <;> unfold hypB1 <;> simp only [htag]
  · exact botInd_nonneg n1 g.r idx
  · omega
  · exact botInd_nonneg n1 (n2 + g.r) idx
  · exact botInd_nonneg n1 g.r idx
  · exact botInd_nonneg n1 g.s idx
  · have := botInd_nonneg n1 g.r idx; have := botInd_nonneg n1 g.s idx; omega
  · exact botInd_nonneg n1 g.s idx

theorem hypB3_nonpos {n1 n2 n3 : Nat} (g : HypProfile n1 n2 n3) (idx : Nat) :
    hypB3 g idx ≤ 0 := by
  cases htag : g.tag <;> unfold hypB3 <;> simp only [htag]
  · omega
  · have := leftInd_nonneg g.i idx; omega
  · have := leftInd_nonneg (n2 + g.r) idx; omega
  · have := leftInd_nonneg g.i idx; omega
  · have := leftInd_nonneg g.i idx; have := leftInd_nonneg g.j idx; omega
  · have := leftInd_nonneg (g.i + 1) idx; omega
  · have := leftInd_nonneg (g.i + 1) idx; omega

/-- Unified pointwise obstruction for the faithful Conjecture 3.7 generator family:
    for any cutoff `B ≥ 1` with `B < n2` and any `p ≥ 3`, if `g` vanishes on `B1` below
    the last `B` rows, then `hypB2 g (n2 - 1) ≥ 0`, and equality forces `hypB3 g (p - 1) = 0`. -/
theorem hyp_faithful_pointwise_B2_B3
    {n1 n2 n3 B p : Nat} (hp : 3 ≤ p) (hB : B < n2)
    (g : HypProfile n1 n2 n3)
    (hB1_zero : ∀ idx, idx < n1 - B → hypB1 g idx = 0) :
    0 ≤ hypB2 g (n2 - 1) ∧ (hypB2 g (n2 - 1) = 0 → hypB3 g (p - 1) = 0) := by
  have hv := g.valid
  cases htag : g.tag <;> simp only [htag] at hv
  · have hle : g.r ≤ B := by
      by_cases hgt : B + 1 ≤ n1
      · have hz := hB1_zero (n1 - (B + 1)) (by omega)
        unfold hypB1 botInd at hz; simp only [htag] at hz; split at hz <;> omega
      · have := hv.2.1; omega
    unfold hypB2 hypB3; simp only [htag]; unfold leftInd
    exact ⟨by split <;> omega, fun _ => trivial⟩
  · unfold hypB2 hypB3; simp only [htag]; unfold botInd leftInd
    constructor
    · split <;> omega
    · intro h; split at h
      · cases h
      · omega
  · have hfalse : False := by
      have hgt : B + 1 ≤ n1 := by omega
      have hz := hB1_zero (n1 - (B + 1)) (by omega)
      unfold hypB1 botInd at hz; simp only [htag] at hz; split at hz <;> omega
    exact False.elim hfalse
  · have hle : g.r ≤ B := by
      by_cases hgt : B + 1 ≤ n1
      · have hz := hB1_zero (n1 - (B + 1)) (by omega)
        unfold hypB1 botInd at hz; simp only [htag] at hz; split at hz <;> omega
      · have := hv.2.1; omega
    unfold hypB2 hypB3; simp only [htag]; unfold botInd leftInd
    constructor
    · split <;> split <;> omega
    · intro h; split at h <;> split at h <;> split <;> omega
  · have hle : g.s ≤ B := by
      by_cases hgt : B + 1 ≤ n1
      · have hz := hB1_zero (n1 - (B + 1)) (by omega)
        unfold hypB1 botInd at hz; simp only [htag] at hz; split at hz <;> omega
      · have := hv.2.2.1; omega
    unfold hypB2 hypB3; simp only [htag]; unfold botInd leftInd
    constructor
    · split <;> split <;> split <;> omega
    · intro h; split at h <;> split at h <;> split at h <;> omega
  · have hle : g.r ≤ B ∧ g.s ≤ B := by
      by_cases hgt : B + 1 ≤ n1
      · have hz := hB1_zero (n1 - (B + 1)) (by omega)
        unfold hypB1 botInd at hz; simp only [htag] at hz
        split at hz <;> split at hz <;> omega
      · exact ⟨by omega, by omega⟩
    unfold hypB2 hypB3; simp only [htag]; unfold botInd leftInd
    constructor
    · split <;> split <;> split <;> omega
    · intro h; split at h <;> split at h <;> split at h <;> (try split) <;> omega
  · have hle : g.s ≤ B := by
      by_cases hgt : B + 1 ≤ n1
      · have hz := hB1_zero (n1 - (B + 1)) (by omega)
        unfold hypB1 botInd at hz; simp only [htag] at hz; split at hz <;> omega
      · have := hv.2.2.1; omega
    unfold hypB2 hypB3; simp only [htag]; unfold botInd leftInd
    constructor
    · split <;> split <;> omega
    · intro h; split at h <;> split at h <;> split <;> omega

/-- Main Theorem 2A (Faithful Conjecture 3.7 vs `H^{(p)}`):
    for ALL `p ≥ 3`, `n1 ≥ p + 1`, `n2 ≥ p + 2`, `n3 ≥ p`, no finite list of faithful
    Conjecture 3.7 generators `{M, N, R, L, A, B, C}` has summed weight `w(H^{(p)})`. -/
theorem disproof_hyp_small_all_p
    (n1 n2 n3 p : Nat)
    (hp : 3 ≤ p) (hn1 : p + 1 ≤ n1) (hn2 : p + 2 ≤ n2) (hn3 : p ≤ n3)
    (gs : List (HypProfile n1 n2 n3))
    (hB1 : ∀ idx, idx < n1 → sumList (fun g => hypB1 g idx) gs = targetB1 n1 p idx)
    (hB2 : ∀ idx, idx < n2 → sumList (fun g => hypB2 g idx) gs = targetB2 p idx)
    (hB3 : ∀ idx, idx < n3 → sumList (fun g => hypB3 g idx) gs = targetB3 p idx) :
    False := by
  have hB1_zero : ∀ g ∈ gs, ∀ idx, idx < n1 - (p + 1) → hypB1 g idx = 0 := by
    intro g hg idx hidx
    have hz := hB1 idx (by omega)
    have ht : targetB1 n1 p idx = 0 := by unfold targetB1 botInd; split <;> split <;> omega
    rw [ht] at hz
    exact sumList_eq_zero_of_nonneg (fun h _ => hypB1_nonneg h idx) hz g hg
  have hpt : ∀ g ∈ gs, 0 ≤ hypB2 g (n2 - 1) ∧ (hypB2 g (n2 - 1) = 0 → hypB3 g (p - 1) = 0) :=
    fun g hg => hyp_faithful_pointwise_B2_B3 hp (by omega : p + 1 < n2) g (hB1_zero g hg)
  have hsum_last := hB2 (n2 - 1) (by omega)
  have ht_last : targetB2 p (n2 - 1) = 0 := by unfold targetB2 leftInd; split <;> omega
  rw [ht_last] at hsum_last
  have hall_b2 := sumList_eq_zero_of_nonneg (fun g hg => (hpt g hg).1) hsum_last
  have hall_b3 : ∀ g ∈ gs, hypB3 g (p - 1) = 0 := fun g hg => (hpt g hg).2 (hall_b2 g hg)
  have hsum_b3_zero : sumList (fun g => hypB3 g (p - 1)) gs = 0 := by
    have : ∀ xs : List (HypProfile n1 n2 n3),
        (∀ g ∈ xs, hypB3 g (p - 1) = 0) → sumList (fun g => hypB3 g (p - 1)) xs = 0 := by
      intro xs hxs
      induction xs with
      | nil => simp [sumList]
      | cons x xs ih =>
        simp only [sumList]
        rw [hxs x (List.Mem.head xs), ih (fun y hy => hxs y (List.Mem.tail x hy))]; omega
    exact this gs hall_b3
  have hk := hB3 (p - 1) (by omega)
  have htk : targetB3 p (p - 1) = -1 := by unfold targetB3 leftInd; split <;> omega
  rw [htk, hsum_b3_zero] at hk
  omega

/-- Main Theorem 2B (Faithful Conjecture 3.7 vs `D_p = det((AB)_{bot(p)}^{left(p)})`):
    for ALL `p ≥ 3`, `n1 ≥ p`, `n2 ≥ p + 1`, `n3 ≥ p` (starting at `(3, 4, 3)`, `n = 10`),
    no finite list of faithful Conjecture 3.7 generators `{M, N, R, L, A, B, C}` has
    summed weight equal to `w(D_p) = alpha(p) - delta(p)`. -/
theorem disproof_hyp_small_detAB_all_p
    (n1 n2 n3 p : Nat)
    (hp : 3 ≤ p) (hn1 : p ≤ n1) (hn2 : p + 1 ≤ n2) (hn3 : p ≤ n3)
    (gs : List (HypProfile n1 n2 n3))
    (hB1 : ∀ idx, idx < n1 → sumList (fun g => hypB1 g idx) gs = targetDB1 n1 p idx)
    (hB2 : ∀ idx, idx < n2 → sumList (fun g => hypB2 g idx) gs = targetDB2 idx)
    (hB3 : ∀ idx, idx < n3 → sumList (fun g => hypB3 g idx) gs = targetDB3 p idx) :
    False := by
  have hB1_zero : ∀ g ∈ gs, ∀ idx, idx < n1 - p → hypB1 g idx = 0 := by
    intro g hg idx hidx
    have hz := hB1 idx (by omega)
    have ht : targetDB1 n1 p idx = 0 := by unfold targetDB1 botInd; split <;> omega
    rw [ht] at hz
    exact sumList_eq_zero_of_nonneg (fun h _ => hypB1_nonneg h idx) hz g hg
  have hpt : ∀ g ∈ gs, 0 ≤ hypB2 g (n2 - 1) ∧ (hypB2 g (n2 - 1) = 0 → hypB3 g (p - 1) = 0) :=
    fun g hg => hyp_faithful_pointwise_B2_B3 hp (by omega : p < n2) g (hB1_zero g hg)
  have hsum_last := hB2 (n2 - 1) (by omega)
  have ht_last : targetDB2 (n2 - 1) = 0 := rfl
  rw [ht_last] at hsum_last
  have hall_b2 := sumList_eq_zero_of_nonneg (fun g hg => (hpt g hg).1) hsum_last
  have hall_b3 : ∀ g ∈ gs, hypB3 g (p - 1) = 0 := fun g hg => (hpt g hg).2 (hall_b2 g hg)
  have hsum_b3_zero : sumList (fun g => hypB3 g (p - 1)) gs = 0 := by
    have : ∀ xs : List (HypProfile n1 n2 n3),
        (∀ g ∈ xs, hypB3 g (p - 1) = 0) → sumList (fun g => hypB3 g (p - 1)) xs = 0 := by
      intro xs hxs
      induction xs with
      | nil => simp [sumList]
      | cons x xs ih =>
        simp only [sumList]
        rw [hxs x (List.Mem.head xs), ih (fun y hy => hxs y (List.Mem.tail x hy))]; omega
    exact this gs hall_b3
  have hk := hB3 (p - 1) (by omega)
  have htk : targetDB3 p (p - 1) = -1 := by unfold targetDB3 leftInd; split <;> omega
  rw [htk, hsum_b3_zero] at hk
  omega

/-- Auxiliary: universal `2×2`, `3×3`, `4×4` determinants over `Int`. -/
def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * det2 a22 a23 a32 a33
  - a12 * det2 a21 a23 a31 a33
  + a13 * det2 a21 a22 a31 a32

def det4
    (m11 m12 m13 m14
     m21 m22 m23 m24
     m31 m32 m33 m34
     m41 m42 m43 m44 : Int) : Int :=
  m11 * det3 m22 m23 m24 m32 m33 m34 m42 m43 m44
  - m12 * det3 m21 m23 m24 m31 m33 m34 m41 m43 m44
  + m13 * det3 m21 m22 m24 m31 m32 m34 m41 m42 m44
  - m14 * det3 m21 m22 m23 m31 m32 m33 m41 m42 m43

/-- Exact evaluation of the `p = 2` lower-unitriangular bordered witness matrix equals `1`. -/
theorem witness_p2_det_one :
    det4 1 0 0 0
         0 1 0 0
         0 0 1 0
         1 0 0 1 = 1 := by
  decide

/-- The faithful `HypProfile` record for Sevostyanova's `B_{4,6}^8` (`r=1, s=3, i=1, j=2`)
    in `(3, 4, 2)` has weight equal to `w(H^{(2)}_{3,4,2})`. Note: weight equality does not
    capture sign or polynomial identity; `H^{(2)}_{3,4,2} = -B_{4,6}^8` is verified over `Z[x]`. -/
theorem b46_8_matches_H2_target :
    let b : HypProfile 3 4 2 :=
      { tag := .B, r := 1, s := 3, i := 1, j := 2, valid := by decide }
    (∀ idx, idx < 3 → hypB1 b idx = targetB1 3 2 idx) ∧
    (∀ idx, idx < 4 → hypB2 b idx = targetB2 2 idx) ∧
    (∀ idx, idx < 2 → hypB3 b idx = targetB3 2 idx) := by
  decide

/-- Pure arithmetic record of the formal weight coincidence at `(4, 5, 3), p = 3`:
    the weight of `M_4` plus the weight of a relaxed (non-polynomial, pole at `N_1 = 0`)
    `C`-type expression `(a=2, d1=1, d2=3, a'=1, d'=1)` equals `w^{(3)}`. -/
theorem relaxed_453_weight_coincidence :
    let wM4  : List Int := [1, 1, 1, 1, -1, -1, -1, -1, 0,  0,  0,  0]
    let wC   : List Int := [0, 0, 1, 1,  0,  0,  0,  1, 0, -1, -1, -1]
    let wTgt : List Int := [1, 1, 2, 2, -1, -1, -1,  0, 0, -1, -1, -1]
    List.zipWith (· + ·) wM4 wC = wTgt := by
  decide

/-- Universal `p = 2` boundary factorization identity over `Int` in 15 variables:
    `H^{(2)}_{3,3,2}(A, B) = -det3(A) * det2(ab31, ab32, b31, b32)`. -/
theorem boundary_factorization_p2
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 b11 b12 b21 b22 b31 b32 : Int) :
    let ab11 := a11 * b11 + a12 * b21 + a13 * b31
    let ab12 := a11 * b12 + a12 * b22 + a13 * b32
    let ab21 := a21 * b11 + a22 * b21 + a23 * b31
    let ab22 := a21 * b12 + a22 * b22 + a23 * b32
    let ab31 := a31 * b11 + a32 * b21 + a33 * b31
    let ab32 := a31 * b12 + a32 * b22 + a33 * b32
    det4 a31 a32 0 0
         a11 a12 ab11 ab12
         a21 a22 ab21 ab22
         a31 a32 ab31 ab32
    = -det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 * det2 ab31 ab32 b31 b32 := by
  dsimp only [det4, det3, det2]
  grind

end SevostyanovaDisproof
