module

public import Mbl.Jacobi.Transport
public import Mbl.Jacobi.OneSide

/-!
# Comparing amplitudes throughout a central interval

Suppose the spectra to the left and right of one site are separated.
The amplitude of a normalized mode anywhere in the central interval
is then controlled by its amplitude at that site. The hopping product
in the estimate extends only over the central interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi

open Chain

variable {n i j l r : ℕ} {A : Chain n} {M T H W : ℝ}

/-- Magnitude bounds and a lower bound on the hopping product through
the selected interval. -/
structure Strip (A : Chain n) (l r : ℕ) (M T : ℝ) : Prop where
  bound : Bounded A M
  left : 1 ≤ l
  right : r ≤ n
  one : 1 ≤ T
  product : 1 ≤ T * |A.segment l r|

def amplitudeCost (n : ℕ) (M T H : ℝ) :=
  transportCost n M T * (1 + M * (2*H*M))

lemma amplitudeCost_nonneg (n : ℕ) (hM : 0 ≤ M) (hT : 0 ≤ T) (hH : 0 ≤ H) :
    0 ≤ amplitudeCost n M T H :=
  mul_nonneg (transportCost_nonneg n hM hT) (by positivity)

namespace Modes

variable (S : Modes A)

/-- A mode is central when its amplitude somewhere in the interval
is at least the reciprocal of W. -/
def Central (a : Fin n) (l r : ℕ) (W : ℝ) : Prop :=
  ∃ j, l ≤ j ∧ j ≤ r ∧ 1 ≤ W * |S.u a j|

theorem amplitude_compare (hs : Strip A l r M T) (hH : 0 ≤ H)
    (hi : l ≤ i) (hi' : i ≤ r)
    (hg : A.WindowGap (above n i) (below n i) H)
    (hj : l ≤ j) (hj' : j ≤ r) (a : Fin n) :
    |S.u a j| ≤ amplitudeCost n M T H * |S.u a i| := by
  have hm := zero_le_one.trans hs.bound.one
  have ht := zero_le_one.trans hs.one
  have hn := hs.right
  have hl := hs.left
  have hp : 0 ≤ transportCost n M T := transportCost_nonneg n hm ht
  have hc : 2*H*M ≤ amplitudeCost n M T H := by
    have hd : 0 ≤ 2*H*M := by positivity
    exact (le_mul_of_one_le_left hd hs.bound.one).trans
      ((le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) (transportCost_one n hs.bound.one hs.one)))
  have hr : 2*H*(M * |S.u a i|) ≤ amplitudeCost n M T H * |S.u a i| := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hd (k : ℕ) (hk : k ≤ n) (m : ℕ) (hu : |S.u a m| ≤ 2*H*(M*|S.u a i|)) :
      |S.u a i| + |A.t k * S.u a m| ≤ (1 + M*(2*H*M)) * |S.u a i| := by
    rw [abs_mul]
    exact (add_le_add_right (mul_le_mul (hs.bound.edge _ hk) hu (abs_nonneg _) hm) _).trans_eq
      (by ring)
  rcases CrossGap.one_side hg hH (S.e a) with ha | ha
  · have hh (k : ℕ) (hk : i < k) : |S.u a k| ≤ 2*H*(M*|S.u a i|) := by
      by_cases h : k ≤ n
      · exact S.above_bound a hs.bound ha (by positivity) hk h
      · rw [S.outside a _ (.inr (by omega)), abs_zero]; positivity
    rcases lt_or_ge i j with hij | hij
    · exact (hh j hij).trans hr
    have h₁ : A.rightData (S.u a) i ≤ (1 + M*(2*H*M)) * |S.u a i| :=
      hd i (by omega) _ (hh (i+1) (by omega))
    have h₂ := transport_left hs.bound (S.energy_bound hs.bound a) hij (by omega)
      (u := S.u a) (fun k h h' => S.eigen a k (by omega) (by omega))
    have h₃ := transport hs.bound ht hs.product hj hij hi' hn
      (by unfold rightData; positivity) (by unfold rightData; positivity) h₂
    rw [amplitudeCost, mul_assoc]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (h₃.trans (mul_le_mul_of_nonneg_left h₁ hp))
  · have hh (k : ℕ) (hk : k < i) : |S.u a k| ≤ 2*H*(M*|S.u a i|) := by
      by_cases h : 1 ≤ k
      · exact S.below_bound a hs.bound ha (by positivity) (by omega) h hk
      · rw [S.outside a _ (.inl (by omega)), abs_zero]; positivity
    rcases lt_or_ge j i with hij | hij
    · exact (hh j hij).trans hr
    have h₁ : A.leftData (S.u a) i ≤ (1 + M*(2*H*M)) * |S.u a i| :=
      hd (i-1) (by omega) _ (hh (i-1) (by omega))
    have h₂ := transport_right hs.bound (S.energy_bound hs.bound a) (by omega) hij (by omega)
      (u := S.u a) (fun k h h' => S.eigen a k (by omega) (by omega))
    have h₃ := transport hs.bound ht hs.product hi hij hj' hn
      (by unfold leftData; positivity) (by unfold leftData; positivity) h₂
    rw [amplitudeCost, mul_assoc]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (h₃.trans (mul_le_mul_of_nonneg_left h₁ hp))

theorem central_lower (hs : Strip A l r M T) (hH : 0 ≤ H)
    (hi : l ≤ i) (hi' : i ≤ r)
    (hg : A.WindowGap (above n i) (below n i) H)
    (hW : 0 ≤ W) (a : Fin n) (ha : S.Central a l r W) :
    1 ≤ W * amplitudeCost n M T H * |S.u a i| := by
  obtain ⟨j,hj,hj',ha⟩ := ha
  rw [mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left (S.amplitude_compare hs hH hi hi' hg hj hj' a) hW)

end Modes

end Mbl.Jacobi
