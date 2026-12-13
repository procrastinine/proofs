module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Max

/-!
# From a sparse power bound to regular variation

For a row correlation g, a scale n is usable with constant C when
j^b g(j) ≤ C n^b g(n) for every j ≤ n. Along such lengths one
may have a much better spectral estimate than at a general length.
A doubling ratio with a strict margin propagates the estimate.

Here b and x are exponents of the correlation itself, twice the
one-arm exponents in the thermal application.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Quench.Sparse

def scale (g : ℕ → ℝ) (b : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ b * g n

def Usable (g : ℕ → ℝ) (b C : ℝ) (n : ℕ) : Prop :=
  ∀ j ≤ n, scale g b j ≤ C * scale g b n

def lengths (g : ℕ → ℝ) (b C : ℝ) : Filter ℕ :=
  atTop ⊓ 𝓟 {n | Usable g b C n}

variable {g : ℕ → ℝ} {b C : ℝ}

theorem records (hs : ∀ B : ℝ, ∃ n, B < scale g b n) (hC : 1 ≤ C) :
    ∃ᶠ n in atTop, Usable g b C n := by
  rw [frequently_atTop]
  intro m
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range (m+1)) (scale g b)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k, hk⟩ := hs (max (scale g b j) 0)
  obtain ⟨n, hn, hn'⟩ := Finset.exists_max_image (Finset.range (k+1)) (scale g b)
    ⟨k, Finset.mem_range.mpr (by omega)⟩
  have h := hk.trans_le (hn' k (Finset.mem_range.mpr (by omega)))
  refine ⟨n, ?_, ?_⟩
  · by_contra! e
    exact (lt_of_le_of_lt (le_max_left _ _) h).not_ge
      (hj n (Finset.mem_range.mpr (by omega)))
  · intro l hl
    have hn0 := (lt_of_le_of_lt (le_max_right _ _) h).le
    exact (hn' l (Finset.mem_range.mpr (by
      rw [Finset.mem_range] at hn
      omega))).trans (le_mul_of_one_le_left hn0 hC)

theorem between (hg : Antitone g) (hp : ∀ i, 0 < g i) (hb : 0 < b)
    {i j : ℕ} (hl : i ≤ j) (hr : j ≤ 2*i) :
    scale g b j ≤ (2 : ℝ) ^ b * scale g b i := by
  have hc : (j : ℝ) ≤ 2 * (i : ℝ) := by exact_mod_cast hr
  unfold scale
  calc
    _ ≤ (2 * (i : ℝ)) ^ b * g i :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hc hb.le)
        (hg hl) (hp _).le (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]

/-- It suffices to advance one step on the good lengths. -/
theorem propagate (hg : Antitone g) (hp : ∀ i, 0 < g i) (hb : 0 < b)
    (hs : ∀ B : ℝ, ∃ n, B < scale g b n)
    (had : ∀ᶠ n in lengths g b ((2 : ℝ)^b), scale g b n ≤ scale g b (2*n)) :
    ∀ᶠ n in atTop, Usable g b ((2 : ℝ)^b * 2^b) n := by
  let d := (2 : ℝ) ^ b
  have hd : 1 ≤ d := Real.one_le_rpow (by norm_num) hb.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_inf_principal.mp had)
  obtain ⟨L, hL, hrecord⟩ := frequently_atTop.mp (records hs hd) (N+1)
  have step : ∀ n ≥ L, Usable g b d n → Usable g b d (2*n) := by
    intro n hn hu j hj
    have hmul := mul_le_mul_of_nonneg_left (hN n (by omega) hu)
      (show (0 : ℝ) ≤ d from le_trans zero_le_one hd)
    by_cases h : j ≤ n
    · exact (hu j h).trans hmul
    · exact (between hg hp hb (by omega : n ≤ j) hj).trans hmul
  have cover : ∀ m : ℕ, L ≤ m →
      ∃ n, L ≤ n ∧ n ≤ m ∧ m ≤ 2*n ∧ Usable g b d (2*n) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm
      by_cases h : L ≤ m
      · obtain ⟨n, hn, hn', h2, hu⟩ := ih h
        by_cases h' : m+1 ≤ 2*n
        · exact ⟨n, hn, by omega, h', hu⟩
        · exact ⟨2*n, by omega, by omega, by omega, step _ (by omega) hu⟩
      · exact ⟨L, le_rfl, hm, by omega, step _ le_rfl hrecord⟩
  apply eventually_atTop.mpr
  refine ⟨L, fun m hm j hj ↦ ?_⟩
  obtain ⟨n, _, hlo, hhi, hu⟩ := cover m hm
  change scale g b j ≤ d * d * scale g b m
  rw [mul_assoc]
  exact (hu j (hj.trans hhi)).trans (mul_le_mul_of_nonneg_left
    (between hg hp hb hhi (by omega)) (zero_le_one.trans hd))

/-- An asymptotic power at just the doubling argument gives the
uniform comparison, provided the limiting power is strictly smaller. -/
theorem all_lengths {x : ℝ} (hg : Antitone g) (hp : ∀ i, 0 < g i) (hb : 0 < b)
    (hs : ∀ B : ℝ, ∃ n, B < scale g b n) (hx : x < b)
    (hr : Tendsto (fun n => g (2*n) / g n) (lengths g b ((2 : ℝ)^b))
      (𝓝 ((2 : ℝ)^(-x)))) :
    lengths g b ((2 : ℝ)^b * 2^b) = atTop := by
  have hmargin := Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num : (1 : ℝ) < 2) (neg_lt_neg hx)
  have h' : ∀ᶠ n in lengths g b ((2 : ℝ)^b), scale g b n ≤ scale g b (2*n) := by
    filter_upwards [hr.eventually_const_lt hmargin] with n hn
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hn
    have h1 : g n ≤ (2 : ℝ)^b * g (2*n) := by
      have h2 := (lt_div_iff₀ (hp n)).mp hn
      rw [inv_mul_lt_iff₀ (by positivity)] at h2
      exact h2.le
    unfold scale
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity),
      mul_comm ((2 : ℝ)^b), mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  exact inf_eq_left.mpr (le_principal_iff.mpr (propagate hg hp hb hs h'))

/-- Any simultaneous collection of limits verified along comparable
lengths now holds along all lengths. -/
theorem full_limit {x : ℝ} (hg : Antitone g) (hp : ∀ i, 0 < g i) (hb : 0 < b)
    (hs : ∀ B : ℝ, ∃ n, B < scale g b n) (hx : x < b)
    (hr : Tendsto (fun n => g (2*n) / g n) (lengths g b ((2 : ℝ)^b))
      (𝓝 ((2 : ℝ)^(-x)))) {E : Type*} {m : Filter E} {F : ℕ → E}
    (h : Tendsto F (lengths g b ((2 : ℝ)^b * 2^b)) m) :
    Tendsto F atTop m := by
  rwa [all_lengths hg hp hb hs hx hr] at h

end Quench.Sparse
