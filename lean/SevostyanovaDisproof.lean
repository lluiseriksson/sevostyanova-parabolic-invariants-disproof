/-!
  Pure-Init Lean 4.36.0 formalization of the weight-monoid impossibility theorems,
  reverse block induction, boundary factorization (p = 2), and witness identities
  disproving Sevostyanova's (2012, arXiv:1203.4899) Conjectures `conjecture-main`
  and `Hyp-small`.

  No Mathlib, no `sorry`, no `native_decide`, standard axioms only.
-/

namespace SevostyanovaDisproof

/-- Indicator of a bottom interval of size `a` in a block of size `n` (0-indexed). -/
def botInd (n a i : Nat) : Int :=
  if n - a ≤ i ∧ i < n then 1 else 0

/-- Indicator of a left interval of size `d` in a block of size `n` (0-indexed). -/
def leftInd (d i : Nat) : Int :=
  if i < d then 1 else 0

/-- Weight contribution on block 1 (`0 ≤ i < n1`) of a combined minor profile. -/
def wB1 (n1 a i : Nat) : Int := botInd n1 a i

/-- Weight contribution on block 2 (`0 ≤ j < n2`) of a combined minor profile. -/
def wB2 (n2 b c j : Nat) : Int := botInd n2 c j - leftInd b j

/-- Weight contribution on block 3 (`0 ≤ k < n3`) of a combined minor profile. -/
def wB3 (d k : Nat) : Int := -leftInd d k

/-- Target weight of `H^{(p)}_{n1, n2, n3}` on block 1. -/
def targetB1 (n1 p i : Nat) : Int :=
  botInd n1 (p + 1) i + botInd n1 (p - 1) i

/-- Target weight of `H^{(p)}_{n1, n2, n3}` on block 2. -/
def targetB2 (p j : Nat) : Int :=
  -leftInd p j

/-- Target weight of `H^{(p)}_{n1, n2, n3}` on block 3. -/
def targetB3 (p k : Nat) : Int :=
  -leftInd p k

/-- A valid 3-block combined-minor profile `(a, b, c, d)`. -/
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

/-- Reverse block induction lemma for arbitrary `s`-block parabolics:
    if every factor has nonpositive weight on the last block and the sum vanishes,
    then every factor has zero weight on the last block. -/
theorem reverse_induction_block_zero {α : Type} {f : α → Int} {xs : List α}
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

/-- Main Theorem 1 (Disproof of `conjecture-main` for ALL `p ≥ 2`, `n1 ≥ p+1`, `n2 ≥ p+2`, `n3 ≥ p`):
    No finite list of valid 3-block combined-minor profiles has summed weight equal to
    the weight of `H^{(p)}_{n1, n2, n3}`. -/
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

/-- Generator tags for Sevostyanova's `Hyp-small` conjecture (`M, N, L, A, B, C`). -/
inductive HypTag where
  | M | N | L | A | B | C
  deriving DecidableEq, Repr

/-- Weight profile of a `Hyp-small` generator in a 3-block parabolic `(n1, n2, n3)`.
    When `relaxed = false`, `A, B, C` enforce `d2 = d1 + 1` (no intermediate root). -/
structure HypProfile (n1 n2 n3 : Nat) (relaxed : Bool) where
  tag : HypTag
  a1 : Nat
  a2 : Nat
  d1 : Nat
  d2 : Nat
  ap : Nat
  dp : Nat
  valid : match tag with
    | .M => 1 ≤ a1 ∧ a1 ≤ n1 ∧ a1 ≤ n2
    | .N => 1 ≤ d1 ∧ d1 ≤ n3 ∧ d1 ≤ n2
    | .L => 1 ≤ a1 ∧ a1 ≤ n1 ∧ a1 - 1 ≤ n2 ∧ 1 ≤ d1 ∧ d1 ≤ n3 ∧ d1 - 1 ≤ n2
    | .A => 2 ≤ a1 ∧ a1 ≤ n1 ∧ 1 ≤ d1 ∧ d1 < d2 ∧ d2 ≤ n3 ∧
            (ap = a1 - 1 ∨ ap = a1) ∧ 1 ≤ ap ∧ ap ≤ n2 ∧
            (relaxed = true ∨ d2 = d1 + 1)
    | .B => 1 ≤ a2 ∧ a2 < a1 ∧ a1 ≤ n1 ∧ 1 ≤ d1 ∧ d1 < d2 ∧ d2 ≤ n3 ∧
            (dp = d1 ∨ dp = d2) ∧ 1 ≤ dp ∧ dp ≤ n2 ∧
            (relaxed = true ∨ d2 = d1 + 1)
    | .C => 2 ≤ a1 ∧ a1 ≤ n1 ∧ 1 ≤ d1 ∧ d1 < d2 ∧ d2 ≤ n3 ∧
            (ap = a1 - 1 ∨ ap = a1) ∧ 1 ≤ ap ∧ ap ≤ n2 ∧
            (dp = d1 ∨ dp = d2) ∧ 1 ≤ dp ∧ dp ≤ n2 ∧
            (relaxed = true ∨ d2 = d1 + 1)

def hypB1 {n1 n2 n3 : Nat} {rel : Bool} (g : HypProfile n1 n2 n3 rel) (i : Nat) : Int :=
  match g.tag with
  | .M => botInd n1 g.a1 i
  | .N => 0
  | .L => botInd n1 g.a1 i
  | .A => botInd n1 (g.a1 - 1) i + botInd n1 g.a1 i - botInd n1 g.ap i
  | .B => botInd n1 g.a1 i + botInd n1 g.a2 i
  | .C => botInd n1 (g.a1 - 1) i + botInd n1 g.a1 i - botInd n1 g.ap i

def hypB2 {n1 n2 n3 : Nat} {rel : Bool} (g : HypProfile n1 n2 n3 rel) (j : Nat) : Int :=
  match g.tag with
  | .M => -leftInd g.a1 j
  | .N => botInd n2 g.d1 j
  | .L => botInd n2 (g.d1 - 1) j - leftInd (g.a1 - 1) j
  | .A => botInd n2 (g.d1 - 1) j + botInd n2 (g.d2 - 1) j
          - leftInd (g.a1 - 2) j - leftInd (g.a1 - 1) j + leftInd g.ap j
  | .B => botInd n2 (g.d1 - 1) j + botInd n2 (g.d2 - 1) j - botInd n2 g.dp j
          - leftInd (g.a1 - 1) j - leftInd (g.a2 - 1) j
  | .C => botInd n2 (g.d1 - 1) j + botInd n2 (g.d2 - 1) j - botInd n2 g.dp j
          - leftInd (g.a1 - 2) j - leftInd (g.a1 - 1) j + leftInd g.ap j

def hypB3 {n1 n2 n3 : Nat} {rel : Bool} (g : HypProfile n1 n2 n3 rel) (k : Nat) : Int :=
  match g.tag with
  | .M => 0
  | .N => -leftInd g.d1 k
  | .L => -leftInd g.d1 k
  | .A => -leftInd g.d1 k - leftInd g.d2 k
  | .B => -leftInd g.d1 k - leftInd g.d2 k + leftInd g.dp k
  | .C => -leftInd g.d1 k - leftInd g.d2 k + leftInd g.dp k

theorem hypB1_nonneg {n1 n2 n3 : Nat} {rel : Bool}
    (g : HypProfile n1 n2 n3 rel) (i : Nat) : 0 ≤ hypB1 g i := by
  have hv := g.valid
  cases htag : g.tag <;> simp only [htag] at hv <;> unfold hypB1 <;> simp only [htag]
  · exact botInd_nonneg n1 g.a1 i
  · omega
  · exact botInd_nonneg n1 g.a1 i
  · unfold botInd
    rcases hv.2.2.2.2.2.1 with h1 | h2 <;>
    split <;> split <;> split <;> omega
  · have := botInd_nonneg n1 g.a1 i; have := botInd_nonneg n1 g.a2 i; omega
  · unfold botInd
    rcases hv.2.2.2.2.2.1 with h1 | h2 <;>
    split <;> split <;> split <;> omega

theorem hypB3_nonpos {n1 n2 n3 : Nat} {rel : Bool}
    (g : HypProfile n1 n2 n3 rel) (k : Nat) : hypB3 g k ≤ 0 := by
  have hv := g.valid
  cases htag : g.tag <;> simp only [htag] at hv <;> unfold hypB3 <;> simp only [htag]
  · omega
  · have := leftInd_nonneg g.d1 k; omega
  · have := leftInd_nonneg g.d1 k; omega
  · have := leftInd_nonneg g.d1 k; have := leftInd_nonneg g.d2 k; omega
  · unfold leftInd
    rcases hv.2.2.2.2.2.2.1 with h1 | h2 <;>
    split <;> split <;> split <;> omega
  · unfold leftInd
    rcases hv.2.2.2.2.2.2.2.2.1 with h1 | h2 <;>
    split <;> split <;> split <;> omega

theorem hyp_strict_pointwise_B2_B3
    {n1 n2 n3 p : Nat} (hp : 3 ≤ p) (hn2 : p + 2 ≤ n2)
    (g : HypProfile n1 n2 n3 false)
    (hB1_zero : ∀ i, i < n1 - (p + 1) → hypB1 g i = 0)
    (hB3_zero : ∀ k, p ≤ k → k < n3 → hypB3 g k = 0) :
    0 ≤ hypB2 g (n2 - 1) ∧ (hypB2 g (n2 - 1) = 0 → hypB3 g (p - 1) = 0) := by
  have hv := g.valid
  cases htag : g.tag <;> simp only [htag] at hv
  · have hle : g.a1 ≤ p + 1 := by
      by_cases hgt : p + 2 ≤ n1
      · have hz := hB1_zero (n1 - (p + 2)) (by omega)
        unfold hypB1 botInd at hz; simp only [htag] at hz; split at hz <;> omega
      · have := hv.2.1; omega
    unfold hypB2 hypB3; simp only [htag]; unfold leftInd
    exact ⟨by split <;> omega, fun _ => trivial⟩
  · have hdle : g.d1 ≤ p := by
      by_cases hgt : p < n3
      · have hz := hB3_zero p (by omega) hgt
        unfold hypB3 leftInd at hz; simp only [htag] at hz; split at hz <;> omega
      · have := hv.2.1; omega
    unfold hypB2 hypB3; simp only [htag]; unfold botInd leftInd
    constructor
    · split <;> omega
    · intro h; split at h
      · cases h
      · split <;> omega
  · have hle : g.a1 ≤ p + 1 := by
      by_cases hgt : p + 2 ≤ n1
      · have hz := hB1_zero (n1 - (p + 2)) (by omega)
        unfold hypB1 botInd at hz; simp only [htag] at hz; split at hz <;> omega
      · have := hv.2.1; omega
    have hdle : g.d1 ≤ p := by
      by_cases hgt : p < n3
      · have hz := hB3_zero p (by omega) hgt
        unfold hypB3 leftInd at hz; simp only [htag] at hz; split at hz <;> omega
      · have := hv.2.2.2.2.1; omega
    unfold hypB2 hypB3; simp only [htag]; unfold botInd leftInd
    constructor
    · split <;> split <;> omega
    · intro h; split at h <;> split at h <;> split <;> omega
  · have hneg_le : leftInd (g.a1 - 2) (n2 - 1) + leftInd (g.a1 - 1) (n2 - 1) - leftInd g.ap (n2 - 1) ≤ 0 := by
      have ha1_eff : (if g.ap = g.a1 then g.a1 - 1 else g.a1) ≤ p + 1 := by
        by_cases hgt : p + 2 ≤ n1
        · have hz := hB1_zero (n1 - (p + 2)) (by omega)
          unfold hypB1 botInd at hz; simp only [htag] at hz
          rcases hv.2.2.2.2.2.1 with h1 | h2
          · have hne : g.ap ≠ g.a1 := by have := hv.1; omega
            rw [h1] at hz; simp only [hne, ↓reduceIte]
            split at hz <;> split at hz <;> omega
          · rw [h2] at hz ⊢; simp only [↓reduceIte]
            split at hz <;> split at hz <;> omega
        · have := hv.2.1; split <;> omega
      rcases hv.2.2.2.2.2.1 with h1 | h2
      · have : g.a1 ≤ p + 1 := by
          have hne : g.ap ≠ g.a1 := by have := hv.1; omega
          simpa [hne] using ha1_eff
        unfold leftInd; rw [h1]; split <;> split <;> omega
      · have : g.a1 - 1 ≤ p + 1 := by simpa [h2] using ha1_eff
        unfold leftInd; rw [h2]; split <;> split <;> split <;> omega
    have hdle : g.d2 ≤ p := by
      by_cases hgt : p < n3
      · have hz := hB3_zero p (by omega) hgt
        unfold hypB3 leftInd at hz; simp only [htag] at hz
        split at hz <;> split at hz <;> omega
      · have := hv.2.2.2.2.1; omega
    have hstep : g.d2 = g.d1 + 1 := by
      rcases hv.2.2.2.2.2.2.2.2 with hfalse | heq
      · cases hfalse
      · exact heq
    have hB2ge : botInd n2 (g.d1 - 1) (n2 - 1) + botInd n2 (g.d2 - 1) (n2 - 1) ≤ hypB2 g (n2 - 1) := by
      unfold hypB2; simp only [htag]; omega
    unfold hypB3; simp only [htag]; unfold botInd at hB2ge; unfold leftInd
    constructor
    · split at hB2ge <;> split at hB2ge <;> omega
    · intro h
      split at hB2ge <;> split at hB2ge <;> split <;> split <;> omega
  · have hle : g.a1 ≤ p + 1 ∧ g.a2 ≤ p + 1 := by
      by_cases hgt : p + 2 ≤ n1
      · have hz := hB1_zero (n1 - (p + 2)) (by omega)
        unfold hypB1 botInd at hz; simp only [htag] at hz
        split at hz <;> split at hz <;> omega
      · exact ⟨by have := hv.2.2.1; omega, by have := hv.2.1; have := hv.2.2.1; omega⟩
    have hdle : g.d1 ≤ p ∧ (g.dp = g.d1 → g.d2 ≤ p) := by
      constructor
      · by_cases hgt : p < n3
        · have hz := hB3_zero p (by omega) hgt
          unfold hypB3 leftInd at hz; simp only [htag] at hz
          rcases hv.2.2.2.2.2.2.1 with h1 | h2
          · rw [h1] at hz; split at hz <;> split at hz <;> omega
          · rw [h2] at hz; split at hz <;> split at hz <;> omega
        · have := hv.2.2.2.2.1; omega
      · intro h1
        by_cases hgt : p < n3
        · have hz := hB3_zero p (by omega) hgt
          unfold hypB3 leftInd at hz; simp only [htag] at hz
          rw [h1] at hz; split at hz <;> split at hz <;> omega
        · have := hv.2.2.2.2.2.1; omega
    have hstep : g.d2 = g.d1 + 1 := by
      rcases hv.2.2.2.2.2.2.2.2.2 with hfalse | heq
      · cases hfalse
      · exact heq
    unfold hypB2 hypB3; simp only [htag]; unfold botInd leftInd
    have hdp := hv.2.2.2.2.2.2.1
    constructor
    · rcases hdp with hd1 | hd2
      · have hd2le := hdle.2 hd1
        rw [hd1]; split <;> split <;> split <;> split <;> split <;> omega
      · have hd1le := hdle.1
        rw [hd2]; split <;> split <;> split <;> split <;> split <;> omega
    · intro h
      rcases hdp with hd1 | hd2
      · have hd2le := hdle.2 hd1
        rw [hd1] at h ⊢
        split at h <;> split at h <;> split at h <;> split at h <;> split at h <;>
          (try split) <;> (try split) <;> omega
      · have hd1le := hdle.1
        rw [hd2] at h ⊢
        split at h <;> split at h <;> split at h <;> split at h <;> split at h <;>
          (try split) <;> (try split) <;> omega
  · have hneg_le : leftInd (g.a1 - 2) (n2 - 1) + leftInd (g.a1 - 1) (n2 - 1) - leftInd g.ap (n2 - 1) ≤ 0 := by
      have ha1_eff : (if g.ap = g.a1 then g.a1 - 1 else g.a1) ≤ p + 1 := by
        by_cases hgt : p + 2 ≤ n1
        · have hz := hB1_zero (n1 - (p + 2)) (by omega)
          unfold hypB1 botInd at hz; simp only [htag] at hz
          rcases hv.2.2.2.2.2.1 with h1 | h2
          · have hne : g.ap ≠ g.a1 := by have := hv.1; omega
            rw [h1] at hz; simp only [hne, ↓reduceIte]
            split at hz <;> split at hz <;> omega
          · rw [h2] at hz ⊢; simp only [↓reduceIte]
            split at hz <;> split at hz <;> omega
        · have := hv.2.1; split <;> omega
      rcases hv.2.2.2.2.2.1 with h1 | h2
      · have : g.a1 ≤ p + 1 := by
          have hne : g.ap ≠ g.a1 := by have := hv.1; omega
          simpa [hne] using ha1_eff
        unfold leftInd; rw [h1]; split <;> split <;> omega
      · have : g.a1 - 1 ≤ p + 1 := by simpa [h2] using ha1_eff
        unfold leftInd; rw [h2]; split <;> split <;> split <;> omega
    have hdle : g.d1 ≤ p ∧ (g.dp = g.d1 → g.d2 ≤ p) := by
      constructor
      · by_cases hgt : p < n3
        · have hz := hB3_zero p (by omega) hgt
          unfold hypB3 leftInd at hz; simp only [htag] at hz
          rcases hv.2.2.2.2.2.2.2.2.1 with h1 | h2
          · rw [h1] at hz; split at hz <;> split at hz <;> omega
          · rw [h2] at hz; split at hz <;> split at hz <;> omega
        · have := hv.2.2.1; omega
      · intro h1
        by_cases hgt : p < n3
        · have hz := hB3_zero p (by omega) hgt
          unfold hypB3 leftInd at hz; simp only [htag] at hz
          rw [h1] at hz; split at hz <;> split at hz <;> omega
        · have := hv.2.2.2.2.1; omega
    have hstep : g.d2 = g.d1 + 1 := by
      rcases hv.2.2.2.2.2.2.2.2.2.2.2 with hfalse | heq
      · cases hfalse
      · exact heq
    have hB2ge :
        botInd n2 (g.d1 - 1) (n2 - 1) + botInd n2 (g.d2 - 1) (n2 - 1) - botInd n2 g.dp (n2 - 1) ≤ hypB2 g (n2 - 1) := by
      unfold hypB2; simp only [htag]; omega
    unfold hypB3; simp only [htag]; unfold botInd at hB2ge; unfold leftInd
    have hdp := hv.2.2.2.2.2.2.2.2.1
    constructor
    · rcases hdp with hd1 | hd2
      · have hd2le := hdle.2 hd1
        rw [hd1] at hB2ge; split at hB2ge <;> split at hB2ge <;> split at hB2ge <;> omega
      · have hd1le := hdle.1
        rw [hd2] at hB2ge; split at hB2ge <;> split at hB2ge <;> split at hB2ge <;> omega
    · intro h
      rcases hdp with hd1 | hd2
      · have hd2le := hdle.2 hd1
        rw [hd1] at hB2ge ⊢
        split at hB2ge <;> split at hB2ge <;> split at hB2ge <;>
          (try split) <;> (try split) <;> omega
      · have hd1le := hdle.1
        rw [hd2] at hB2ge ⊢
        split at hB2ge <;> split at hB2ge <;> split at hB2ge <;>
          (try split) <;> (try split) <;> omega

/-- Main Theorem 2 (Complete disproof of Sevostyanova's `Hyp-small`):
    For ALL `p ≥ 3`, `n1 ≥ p + 1`, `n2 ≥ p + 2`, `n3 ≥ p`, NO finite list of strict
    `Hyp-small` generators `(M, N, L, A, B, C)` has summed weight equal to `w(H^{(p)})`. -/
theorem disproof_hyp_small_all_p
    (n1 n2 n3 p : Nat)
    (hp : 3 ≤ p) (hn1 : p + 1 ≤ n1) (hn2 : p + 2 ≤ n2) (hn3 : p ≤ n3)
    (gs : List (HypProfile n1 n2 n3 false))
    (hB1 : ∀ i, i < n1 → sumList (fun g => hypB1 g i) gs = targetB1 n1 p i)
    (hB2 : ∀ j, j < n2 → sumList (fun g => hypB2 g j) gs = targetB2 p j)
    (hB3 : ∀ k, k < n3 → sumList (fun g => hypB3 g k) gs = targetB3 p k) :
    False := by
  have hB1_zero : ∀ g ∈ gs, ∀ i, i < n1 - (p + 1) → hypB1 g i = 0 := by
    intro g hg i hi
    have hz := hB1 i (by omega)
    have ht : targetB1 n1 p i = 0 := by unfold targetB1 botInd; split <;> split <;> omega
    rw [ht] at hz
    exact sumList_eq_zero_of_nonneg (fun h _ => hypB1_nonneg h i) hz g hg
  have hB3_zero : ∀ g ∈ gs, ∀ k, p ≤ k → k < n3 → hypB3 g k = 0 := by
    intro g hg k hk hkn
    have hz := hB3 k hkn
    have ht : targetB3 p k = 0 := by unfold targetB3 leftInd; split <;> omega
    rw [ht] at hz
    exact reverse_induction_block_zero (fun h _ => hypB3_nonpos h k) hz g hg
  have hpt : ∀ g ∈ gs, 0 ≤ hypB2 g (n2 - 1) ∧ (hypB2 g (n2 - 1) = 0 → hypB3 g (p - 1) = 0) :=
    fun g hg => hyp_strict_pointwise_B2_B3 hp hn2 g (hB1_zero g hg) (hB3_zero g hg)
  have hsum_last := hB2 (n2 - 1) (by omega)
  have ht_last : targetB2 p (n2 - 1) = 0 := by unfold targetB2 leftInd; split <;> omega
  rw [ht_last] at hsum_last
  have hall_b2 := sumList_eq_zero_of_nonneg (fun g hg => (hpt g hg).1) hsum_last
  have hall_b3 : ∀ g ∈ gs, hypB3 g (p - 1) = 0 := fun g hg => (hpt g hg).2 (hall_b2 g hg)
  have hsum_b3_zero : sumList (fun g => hypB3 g (p - 1)) gs = 0 := by
    have : ∀ xs : List (HypProfile n1 n2 n3 false),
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

/-- Exact evaluation of `H^{(2)}` on the lower-unitriangular `0/1` witness equals `1`. -/
theorem witness_p2_det_one :
    det4 1 0 0 0
         0 1 0 0
         0 0 1 0
         1 0 0 1 = 1 := by
  decide

/-- Exact weight equality showing `B_{1,3}^8` in `(3, 4, 2)` shares `w(H^{(2)}_{3,4,2})`. -/
theorem b13_8_matches_H2_target :
    (∀ i, i < 3 → botInd 3 3 i + botInd 3 1 i = targetB1 3 2 i) ∧
    (∀ j, j < 4 → -leftInd 2 j + botInd 4 1 j - botInd 4 1 j = targetB2 2 j) ∧
    (∀ k, k < 2 → -leftInd 2 k - leftInd 1 k + leftInd 1 k = targetB3 2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; unfold targetB1 botInd; split <;> split <;> omega
  · intro j hj; unfold targetB2 leftInd; omega
  · intro k hk; unfold targetB3 leftInd; omega

/-- Constructive witness showing why `n2 ≥ p + 3` is needed under the relaxed rule
    (`d2 > d1` allowed): at `(4, 5, 3), p = 3`, `C(2, 1, 3, ap=1, dp=1) + M_4` hits target. -/
theorem hyp_small_relaxed_453_coincidence :
    let c : HypProfile 4 5 3 true :=
      { tag := .C, a1 := 2, a2 := 0, d1 := 1, d2 := 3, ap := 1, dp := 1,
        valid := by decide }
    let m : HypProfile 4 5 3 true :=
      { tag := .M, a1 := 4, a2 := 0, d1 := 0, d2 := 0, ap := 0, dp := 0,
        valid := by decide }
    (∀ i, i < 4 → sumList (fun g => hypB1 g i) [c, m] = targetB1 4 3 i) ∧
    (∀ j, j < 5 → sumList (fun g => hypB2 g j) [c, m] = targetB2 3 j) ∧
    (∀ k, k < 3 → sumList (fun g => hypB3 g k) [c, m] = targetB3 3 k) := by
  decide

/-- Generalized Cauchy-Binet identity for the `p = 2` bordered determinant:
    `det4(a31, a32, 0, 0; a11, a12, ab11, ab12; a21, a22, ab21, ab22; a31, a32, ab31, ab32)`
    equals `sum_{r < s} (a31 * det3(A_{[2,r,s]}) - a32 * det3(A_{[1,r,s]})) * det2(B_{[r,s]})`
    for `n2 = 3`, specializing to `-det3(A) * det2(ab31, ab32, b31, b32)` over ALL `Int`! -/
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
