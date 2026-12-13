module

public import Mbl.TraceBasis.Scales

/-!
# Simultaneous approximation in a complete distance space

Suppose each good approximation at scale m admits an update at every
larger scale l, with squared distance at most 16 e_m + 8 e_l. Selecting
the first scales where the error quarters gives a sequence converging to
one common limit. The limit has approximants of error at most 17 √e_m at
every m, with the constant halved at the selected scales.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X] {e : ℕ → ℝ} {k : ℕ → ℕ}
    {Good : ℕ → X → Prop} {V : ℕ → X}

/-- A common limit with an approximating sequence and estimates
at every index, including the indices between successive updates. -/
structure Approximation (e : ℕ → ℝ) (Good : ℕ → X → Prop)
    (k : ℕ → ℕ) (V : ℕ → X) (u : X) : Prop where
  scales : Scales e k
  good : ∀ n, Good (k n) (V n)
  step : ∀ n, dist (V (n+1)) (V n) ^ 2 ≤ 16 * e (k n) + 8 * e (k (n+1))
  limit : Tendsto V atTop (𝓝 u)
  selected : ∀ n, dist u (V n) ≤ (17 / 2) * Real.sqrt (e (k n))
  all : ∀ m, ∃ n, k n ≤ m ∧ dist u (V n) ≤ 17 * Real.sqrt (e m)

lemma Scales.iterate (hk : Scales e k) (h₀ : ∃ x, Good 0 x)
    (hstep : ∀ m l, m < l → ∀ x, Good m x →
      ∃ y, Good l y ∧ dist y x ^ 2 ≤ 16 * e m + 8 * e l) :
    ∃ V : ℕ → X, (∀ n, Good (k n) (V n)) ∧
      ∀ n, dist (V (n+1)) (V n) ^ 2 ≤ 16 * e (k n) + 8 * e (k (n+1)) := by
  obtain ⟨x, hx⟩ := h₀
  let E (n : ℕ) := {x // Good (k n) x}
  have he (n : ℕ) (v : E n) :
      ∃ w : E (n+1), dist w.val v.val ^ 2 ≤ 16 * e (k n) + 8 * e (k (n+1)) := by
    obtain ⟨w, hw, hd⟩ := hstep _ _ (hk.strict (Nat.lt_succ_self n)) v.val v.prop
    exact ⟨⟨w, hw⟩, hd⟩
  let V : ∀ n, E n := Nat.rec (motive := E) ⟨x, by rwa [hk.start]⟩
    (fun n v => (he n v).choose)
  exact ⟨fun n => (V n).val, fun n => (V n).prop, fun n => (he n (V n)).choose_spec⟩

lemma Scales.geometric (hk : Scales e k) (hn : ∀ n, 0 ≤ e n)
    (hd : ∀ n, dist (V (n+1)) (V n) ^ 2 ≤ 16 * e (k n) + 8 * e (k (n+1)))
    (n j : ℕ) :
    dist (V (n+j)) (V (n+(j+1))) ≤ (17 / 2 * Real.sqrt (e (k n))) / 2 / 2 ^ j := by
  have hl (m : ℕ) : dist (V (m+1)) (V m) ≤ 17 / 4 * Real.sqrt (e (k m)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (hn _)]
    linarith [hd m, hk.quarter m, hn (k m)]
  rw [← Nat.add_assoc, dist_comm]
  refine (hl (n+j)).trans ((mul_le_mul_of_nonneg_left (hk.tail hn n j)
    (by norm_num : (0:ℝ) ≤ 17 / 4)).trans_eq ?_)
  ring

lemma Scales.extend (hk : Scales e k) (hn : ∀ n, 0 ≤ e n)
    {u : X} (hd : ∀ n, dist u (V n) ≤ (17 / 2) * Real.sqrt (e (k n))) (m : ℕ) :
    ∃ n, k n ≤ m ∧ dist u (V n) ≤ 17 * Real.sqrt (e m) := by
  obtain ⟨n, h1, _, h2⟩ := hk.preceding hn m
  have he : Real.sqrt (e (k n)) ≤ 2 * Real.sqrt (e m) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (hn _)]
    exact ⟨by positivity, by linarith⟩
  exact ⟨n, h1, by linarith [hd n]⟩

/-- Construct one limit for all scales. The initial error may be
arbitrarily large, and there is no prescribed rate of decay. -/
theorem simultaneous_limit [CompleteSpace X] (hn : ∀ n, 0 ≤ e n) (hm : Antitone e)
    (he : Tendsto e atTop (𝓝 0)) (h₀ : ∃ x, Good 0 x)
    (hstep : ∀ m l, m < l → ∀ x, Good m x →
      ∃ y, Good l y ∧ dist y x ^ 2 ≤ 16 * e m + 8 * e l) :
    ∃ k V u, Approximation e Good k V u := by
  obtain ⟨k, hk⟩ := exists_scales hn hm he
  obtain ⟨V, hv, hd⟩ := hk.iterate h₀ hstep
  have hc : CauchySeq V := by
    have h := cauchySeq_of_le_geometric_two (f := fun j => V (0+j)) (hk.geometric hn hd 0)
    simpa only [zero_add] using h
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  have hs (n : ℕ) : dist u (V n) ≤ (17 / 2) * Real.sqrt (e (k n)) := by
    have ht : Tendsto (fun j => V (n+j)) atTop (𝓝 u) := by
      simpa only [Function.comp_def, Nat.add_comm n] using hu.comp (tendsto_add_atTop_nat n)
    have hl := dist_le_of_le_geometric_two_of_tendsto₀ (f := fun j => V (n+j))
      (hk.geometric hn hd n) ht
    rwa [Nat.add_zero, dist_comm] at hl
  exact ⟨k, V, u, hk, hv, hd, hu, hs, hk.extend hn hs⟩

end Mbl.TraceBasis
