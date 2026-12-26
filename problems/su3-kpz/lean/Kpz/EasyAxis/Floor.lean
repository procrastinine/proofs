import Kpz.EasyAxis.Window

/-!
# The first-moment floor of the XXZ chain

At a wavevector `k ≠ 0` the rows at the parameter `θ_s` give `∫ |ω| dS_k ≥ (s/2) D_k²` for every
`s ≥ 1` with `η(s+1) ≤ 1` and `(s+1)² D_k ≤ 1.84` (`row_floor`). The largest such `s` gives
`first_moment_floor`: for `0 < η ≤ 1/4` and `0 < D_k ≤ 1/10`,

`∫ |ω| dS_k ≥ min(D_k²/(4η), 0.33 D_k^{3/2})`.
-/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace Kpz.EasyAxis

open Kpz.Setting Kpz.Fibre Kpz.ZeroMomentum Kpz.CurrentBound

variable {η : ℝ}

/-- **One row at a nonzero wavevector.** -/
theorem row_floor (hη : 0 < η) (hη' : η ≤ 1 / 4) {s : ℕ} (hs : η * (s + 1) ≤ 1) {k : ℝ}
    (hk : (s + 1 : ℝ) ^ 2 * Dk k ≤ 1.84) :
    (s : ℝ) / 2 * Dk k ^ 2 ≤ m1 ((bond η).Sk charge k) := by
  obtain ⟨κ, _, ν, p, X⟩ := rows s hη (sin_angle_ne s hη hs)
  refine le_trans ?_ (X.row.floor (bond_conserves η) charge_herm charge_ne_zero charge_trace
    (iota_pos η) k)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := (rowCurrent_bounds s hη hs hη').1
  have hD : ∀ i, Dk k ≤ 1 - ν i := fun i => by
    have h2 := (eigenvalue_bounds s hη hs X i).2
    have h3 : (0 : ℝ) < (s + 1) ^ 2 := by positivity
    exact le_of_mul_le_mul_left (by linarith) h3
  have h5 : 1 / 2 * rowCurrent η s (angle η s) ≤ ChannelRow.flux charge ν
      (fun i => p i * (1 - ν i))
      ((-(2 * Real.sinh η * Real.sin (2 * angle η s) / weight η s (angle η s)) : ℝ) : ℂ) k := by
    refine (le_of_eq ?_).trans (ChannelRow.le_flux (by rw [chi_charge]; norm_num) X.nonneg
      (fun i => (eigenvalue_bounds s hη hs X i).1) (fun i => by linarith [X.lt_one i]) hD)
    rw [← X.flux_zero, ChannelRow.flux_zero X.row.radius X.row.nonneg,
      sum_congr rfl fun i _ => mul_div_cancel_right₀ (p i) (X.lt_one i).ne']
    ring
  linarith

/-- **First-moment floor** (xxz:thm:floor). -/
theorem first_moment_floor (hη : 0 < η) (hη' : η ≤ 1 / 4) {k : ℝ} (hk0 : 0 < Dk k)
    (hk : Dk k ≤ 1 / 10) :
    min (Dk k ^ 2 / (4 * η)) (0.33 * Dk k ^ ((3 : ℝ) / 2)) ≤ m1 ((bond η).Sk charge k) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt (Dk k) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.sqrt_pos.2 hk0
  have hu2 : u ^ 2 = Dk k := by rw [hu]; exact Real.sq_sqrt hk0.le
  have hu3 : Dk k ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [hu, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hu1 : u ≤ 0.317 := le_of_sq_le_sq (by rw [hu2]; norm_num; linarith) (by norm_num)
  -- the two restrictions on the size of the auxiliary space
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊1 / η⌋₊ := ⟨_, rfl⟩
  have hinv : 4 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have hn1 : (n : ℝ) ≤ 1 / η := by rw [hn]; exact Nat.floor_le (by positivity)
  have hn2 : 1 / η < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have hn4 : 4 ≤ n := by rw [hn]; exact Nat.le_floor (by exact_mod_cast hinv)
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊1.356 / u⌋₊ := ⟨_, rfl⟩
  have hinv' : 4 ≤ 1.356 / u := by rw [le_div_iff₀ hu0]; linarith
  have hN1 : (N : ℝ) ≤ 1.356 / u := by rw [hN]; exact Nat.floor_le (by positivity)
  have hN2 : 1.356 / u < N + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  have hN4 : 4 ≤ N := by rw [hN]; exact Nat.le_floor (by exact_mod_cast hinv')
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + 1 = min n N := ⟨min n N - 1, by omega⟩
  have hsn : (s : ℝ) + 1 ≤ n := by exact_mod_cast hs.le.trans (min_le_left _ _)
  have hsN : (s : ℝ) + 1 ≤ N := by exact_mod_cast hs.le.trans (min_le_right _ _)
  have h1 : η * ((s : ℝ) + 1) ≤ 1 := by
    calc η * ((s : ℝ) + 1) ≤ η * (1 / η) := mul_le_mul_of_nonneg_left (hsn.trans hn1) hη.le
      _ = 1 := by field_simp
  have h2 : ((s : ℝ) + 1) * u ≤ 1.356 := by
    have := (hsN.trans hN1); rwa [le_div_iff₀ hu0] at this
  have h3 : ((s : ℝ) + 1) ^ 2 * Dk k ≤ 1.84 := by
    rw [← hu2, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by norm_num)
  refine le_trans ?_ (row_floor hη hη' h1 h3)
  rw [hu3, ← hu2]
  rcases le_total n N with h | h
  · refine (min_le_left _ _).trans ?_
    have h4 : (s : ℝ) + 1 = n := by exact_mod_cast hs.trans (min_eq_left h)
    have h5 : (u ^ 2) ^ 2 / (4 * η) = 1 / η / 4 * (u ^ 2) ^ 2 := by field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (min_le_right _ _).trans ?_
    have h4 : (s : ℝ) + 1 = N := by exact_mod_cast hs.trans (min_eq_right h)
    have h5 : 0.66 ≤ (s : ℝ) * u := by
      have h6 : 1.356 < (N + 1) * u := (div_lt_iff₀ hu0).1 hN2
      rw [← h4] at h6
      nlinarith
    calc 0.33 * u ^ 3 = 0.66 / 2 * u ^ 3 := by ring
      _ ≤ (s : ℝ) * u / 2 * u ^ 3 := by gcongr
      _ = _ := by ring

end Kpz.EasyAxis
