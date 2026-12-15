import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The core and proportional fairness under a change in the coalition quota.
Voters are indexed by range n. Distances to a finite committee use the
nonempty infimum. Testing all candidates is equivalent to testing a minimizer.
-/
noncomputable section
open Finset
namespace Quota

variable {X : Type} {n k q t : ℕ} {α β γ R : ℝ}
  {C W : Finset X} {d : ℕ → X → ℝ}

def threshold (n k : ℕ) (α : ℝ) : ℕ := ⌈α * ((n : ℝ) / k)⌉₊

theorem eligible {S : Finset ℕ} :
    threshold n k α ≤ S.card ↔ α * ((n : ℝ) / k) ≤ (S.card : ℝ) :=
  Nat.ceil_le

def near (d : ℕ → X → ℝ) (W : Finset X) (hW : W.Nonempty) (i : ℕ) :=
  W.inf' hW (d i)

def AC (n t : ℕ) (β : ℝ) (d : ℕ → X → ℝ) (C W : Finset X) (hW : W.Nonempty) :=
  ∀ S ⊆ range n, t ≤ S.card → ∀ c ∈ C,
    ∑ i ∈ S, near d W hW i ≤ β * ∑ i ∈ S, d i c

def PFC (n q : ℕ) (γ : ℝ) (d : ℕ → X → ℝ) (C W : Finset X) (hW : W.Nonempty) :=
  ∀ S ⊆ range n, q ≤ S.card → ∀ c ∈ C, c ∉ W →
    ∃ i ∈ S, near d W hW i ≤ γ * d i c

theorem transfer {hW : W.Nonempty} (hq : 0 < q) (ht : t ≤ q)
    (h : AC n t β d C W hW) : PFC n q β d C W hW := by
  intro S hS hs c hc _
  by_contra! bad
  have hlt := sum_lt_sum_of_nonempty (card_pos.mp (hq.trans_le hs)) bad
  rw [← mul_sum] at hlt
  exact (h S hS (ht.trans hs) c hc).not_gt hlt

theorem quota_bounds (hn : 0 < n) (hk : 0 < k) :
    0 < threshold n k 1 ∧ threshold n k 1 ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold threshold
  rw [one_mul]
  exact ⟨Nat.one_le_ceil_iff.mpr (div_pos hn' (by linarith)),
    Nat.ceil_le.mpr (div_le_self hn'.le hk')⟩

/-- Moving one voter far enough to the right covers all possible excesses. -/
lemma offset {S : Finset ℕ} {f : ℕ → ℝ}
    (hS : S ⊆ range n) (hR : 0 < R)
    (upper : ∀ i ∈ S, f i ≤ R)
    (save : ∃ i ∈ S, f i ≤ -((n : ℝ) + 1) * R) :
    ∑ i ∈ S, f i ≤ 0 := by
  obtain ⟨i, hi, hs⟩ := save
  have hcard : ((S.erase i).card : ℝ) ≤ n := by
    have hc := card_le_card ((erase_subset i S).trans hS)
    rw [card_range] at hc
    exact_mod_cast hc
  have hrest : ∑ j ∈ S.erase i, f j ≤ (n : ℝ) * R := by
    calc
      _ ≤ ∑ _j ∈ S.erase i, R := sum_le_sum fun j hj => upper j (mem_of_mem_erase hj)
      _ = ((S.erase i).card : ℝ) * R := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hR.le
  rw [← sum_erase_add _ _ hi]
  linarith

def winner (n : ℕ) (R : ℝ) (j : ℕ) := R + (j : ℝ) * (n * R)
def winners (n k : ℕ) (R : ℝ) := (range k).image (winner n R)

def pos (n q : ℕ) (R : ℝ) (i : ℕ) :=
  if i < q then -((i : ℝ) + 1) else ((n : ℝ) + 1) * R + (i + 1)

def line (x : ℕ → ℝ) (i : ℕ) (c : ℝ) := |x i - c|

lemma first (n : ℕ) (hk : 0 < k) (R : ℝ) : R ∈ winners n k R := by
  exact mem_image.mpr ⟨0, mem_range.mpr hk, by simp [winner]⟩

lemma second (n : ℕ) (hk : 1 < k) (R : ℝ) : ((n : ℝ) + 1) * R ∈ winners n k R := by
  exact mem_image.mpr ⟨1, mem_range.mpr hk, by simp [winner]; ring⟩

lemma min_winner {w : ℝ} (hR : 0 < R) (hw : w ∈ winners n k R) : R ≤ w := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hw
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hR.le))

lemma winners_card (k : ℕ) (hn : 0 < n) (hR : 0 < R) : (winners n k R).card = k := by
  have hin : Function.Injective (winner n R) := by
    intro i j h
    have hp : 0 < (n : ℝ) * R := mul_pos (by exact_mod_cast hn) hR
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hp.ne' (add_left_cancel h))
  rw [winners, card_image_of_injective _ hin, card_range]

lemma left_cost (hR : 0 < R) (hW : (winners n k R).Nonempty)
    {i : ℕ} (hi : i < q) :
    R + ((i : ℝ) + 1) ≤ near (line (pos n q R)) (winners n k R) hW i := by
  apply Finset.le_inf'
  intro w hw
  have hw' := min_winner hR hw
  simp only [line, pos, if_pos hi]
  linarith [neg_le_abs (-((i : ℝ) + 1) - w)]

lemma fail (hq : q ≤ n) (hR : 0 < R) (hγ : 1 ≤ γ) (hsize : γ * n < R)
    (hW : (winners n k R).Nonempty) :
    ¬ PFC n q γ (line (pos n q R)) (insert 0 (winners n k R)) (winners n k R) hW := by
  intro h
  have hz : (0 : ℝ) ∉ winners n k R := fun hw => hR.not_ge (min_winner hR hw)
  obtain ⟨i, hi, hle⟩ := h (range q) (range_mono hq) (card_range q).ge 0 (mem_insert_self ..) hz
  have hiq := mem_range.mp hi
  have hi' : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show i + 1 ≤ n by omega)
  have hu := (left_cost hR hW hiq).trans hle
  have hp : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  simp only [line, pos, if_pos hiq, sub_zero, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ i + 1 by linarith)] at hu
  linarith [mul_le_mul_of_nonneg_left hi' (show 0 ≤ γ by linarith)]

lemma core (hk : 0 < k) (hR : 0 < R) (hβ : 1 ≤ β)
    (hgap : q < t) (hkq : k = 1 → n ≤ q) (hW : (winners n k R).Nonempty) :
    AC n t β (line (pos n q R)) (insert 0 (winners n k R)) (winners n k R) hW := by
  intro S hS hs c hc
  let x := pos n q R
  let a := near (line x) (winners n k R) hW
  have atMost (i : ℕ) {w : ℝ} (hw : w ∈ winners n k R) : a i ≤ |x i - w| :=
    inf'_le (line x i) hw
  apply le_trans _ (le_mul_of_one_le_left (sum_nonneg fun i _ => abs_nonneg _) hβ)
  rcases mem_insert.mp hc with rfl | hw
  · obtain ⟨i, hi, hqi⟩ : ∃ i ∈ S, q ≤ i := by
      by_contra! hall
      have hsub : S ⊆ range q := fun j hj => mem_range.mpr (hall j hj)
      have hcard := card_le_card hsub
      rw [card_range] at hcard
      omega
    have hk2 : 1 < k := by
      have hin := mem_range.mp (hS hi)
      by_contra h
      have := hkq (by omega)
      omega
    change ∑ j ∈ S, a j ≤ ∑ j ∈ S, line x j 0
    rw [← sub_nonpos, ← sum_sub_distrib]
    apply offset hS hR
    · intro j _
      have hu := atMost j (first n hk R)
      have htri := abs_sub_le (x j) 0 R
      simp only [line, sub_zero, zero_sub, abs_neg, abs_of_pos hR] at htri ⊢
      linarith
    · refine ⟨i, hi, ?_⟩
      have hu := atMost i (second n hk2 R)
      have hx : x i - ((n : ℝ) + 1) * R = (i : ℝ) + 1 := by
        simp [x, pos, if_neg (not_lt.mpr hqi)]
      have hp : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      rw [hx, abs_of_nonneg (by linarith : (0 : ℝ) ≤ i + 1)] at hu
      simp only [line, sub_zero]
      linarith [le_abs_self (x i)]
  · exact sum_le_sum fun i _ => atMost i hw

/-- Real-line counterexamples with n voters and k winners, for any proposed factor. -/
theorem separation (hn : 0 < n) (hk : 0 < k) (hβ : 1 ≤ β) (hγ : 1 ≤ γ)
    (hgap : threshold n k 1 < threshold n k α) :
    ∃ (x : ℕ → ℝ) (C W : Finset ℝ) (hW : W.Nonempty),
      W ⊆ C ∧ W.card = k ∧
      AC n (threshold n k α) β (line x) C W hW ∧
      ¬ PFC n (threshold n k 1) γ (line x) C W hW := by
  let R := (γ + 1) * n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : 0 < R := mul_pos (by linarith) hn'
  have hW : (winners n k R).Nonempty := ⟨R, first n hk R⟩
  have hkq : k = 1 → n ≤ threshold n k 1 := by
    rintro rfl
    simp [threshold]
  refine ⟨pos n (threshold n k 1) R, insert 0 (winners n k R), winners n k R, hW,
    subset_insert .., winners_card k hn hR, core hk hR hβ hgap hkq hW,
    fail (quota_bounds hn hk).2 hR hγ ?_ hW⟩
  unfold R
  linarith

/-- The quantifier over all real-line instances already forces equality of
the two integer thresholds. The forward transfer above works for any distances. -/
theorem classification (hn : 0 < n) (hk : 0 < k) (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    (∃ γ : ℝ, 1 ≤ γ ∧ ∀ (x : ℕ → ℝ) (C W : Finset ℝ) (hW : W.Nonempty),
      W ⊆ C → W.card = k → AC n (threshold n k α) β (line x) C W hW →
      PFC n (threshold n k 1) γ (line x) C W hW) ↔
    threshold n k 1 = threshold n k α := by
  constructor
  · rintro ⟨γ, hγ, h⟩
    have hmono : threshold n k 1 ≤ threshold n k α :=
      Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hα
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    by_contra hne
    obtain ⟨x, C, W, hW, hsub, hc, ha, hf⟩ := separation hn hk hβ hγ (lt_of_le_of_ne hmono hne)
    exact hf (h x C W hW hsub hc ha)
  · exact fun he => ⟨β, hβ, fun _ _ _ _ _ _ => transfer (quota_bounds hn hk).1 he.ge⟩

theorem intermediate (hα : 1 < α) (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    ∃ (x : ℕ → ℝ) (C W : Finset ℝ) (hW : W.Nonempty),
      W ⊆ C ∧ W.card = 2 ∧ AC 4 (threshold 4 2 α) β (line x) C W hW ∧
      ¬ PFC 4 (threshold 4 2 1) γ (line x) C W hW := by
  apply separation (by decide) (by decide) hβ hγ
  have he : threshold 4 2 1 = 2 := by norm_num [threshold]
  rw [he, threshold, Nat.lt_ceil]
  norm_num
  linarith

/-- For the whole open interval the four-voter test includes the grand coalition. -/
theorem tested (hα : 1 < α) (hu : α ≤ 2) :
    threshold 4 2 1 = 2 ∧ 3 ≤ threshold 4 2 α ∧ threshold 4 2 α ≤ 4 := by
  refine ⟨by norm_num [threshold], ?_, ?_⟩
  · change 2 < ⌈α * ((4 : ℕ) / ((2 : ℕ) : ℝ))⌉₊
    rw [Nat.lt_ceil]
    norm_num
    linarith
  · unfold threshold
    rw [Nat.ceil_le]
    norm_num
    linarith

/-- No factor below β works even for co-located voters. -/
theorem sharp (hn : 0 < n) (hk : 0 < k) (hγ : 1 ≤ γ) (hβ : γ < β) (t : ℕ) :
    ∃ (x : ℕ → ℝ) (C W : Finset ℝ) (hW : W.Nonempty),
      W ⊆ C ∧ W.card = k ∧ AC n t β (line x) C W hW ∧
      ¬ PFC n (threshold n k 1) γ (line x) C W hW := by
  have hb : 0 < β := by linarith
  have hW : (winners n k β).Nonempty := ⟨β, first n hk β⟩
  have cost (i : ℕ) : near (line (fun _ => 0)) (winners n k β) hW i = β := by
    apply le_antisymm
    · refine le_trans (inf'_le (line (fun _ => 0) i) (first n hk β)) ?_
      simp [line, abs_of_pos hb]
    · apply Finset.le_inf'
      intro w hw
      simp only [line, zero_sub, abs_neg]
      exact (min_winner hb hw).trans (le_abs_self _)
  refine ⟨fun _ => 0, insert 1 (winners n k β), winners n k β, hW, subset_insert ..,
    winners_card k hn hb, ?_, ?_⟩
  · intro S _ _ c hc
    have hc' : 1 ≤ c := by
      rcases mem_insert.mp hc with rfl | hw
      · exact le_rfl
      · exact hγ.trans (hβ.le.trans (min_winner hb hw))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [cost]
    simp only [line, zero_sub, abs_neg]
    exact le_mul_of_one_le_right hb.le (hc'.trans (le_abs_self _))
  · intro h
    have ho : (1 : ℝ) ∉ winners n k β := by
      intro hw
      linarith [min_winner hb hw]
    have hcard : threshold n k 1 ≤ (range n).card := by
      rw [card_range]
      exact (quota_bounds hn hk).2
    obtain ⟨i, _, hi⟩ := h (range n) (by exact Subset.rfl) hcard 1 (mem_insert_self ..) ho
    rw [cost] at hi
    exact hβ.not_ge (by simpa [line] using hi)

#print axioms Quota.tested
#print axioms Quota.eligible
#print axioms Quota.transfer
#print axioms Quota.separation
#print axioms Quota.classification
#print axioms Quota.intermediate
#print axioms Quota.sharp

end Quota
