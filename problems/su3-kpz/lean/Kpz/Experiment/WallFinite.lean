import Kpz.Experiment.WallWeights
import Kpz.Experiment.WallVolume

/-!
# The tilted estimate for the finite chain

The estimate of `Kpz.Experiment.WallWeights` for `V = e^{-itH_Λ}` on `Λ_N = [-N+1, N]` and the wall
signs `s_x` (thm:wall (ii)).  Here `E_0 J² = ‖A_N‖²` and `E_0[L J] = ω_μ(A_N)` with
`A_N = ∫_0^t τ^N_u(j_0) du` (`wmean_tiltJ_sq`, `wallTraceTransfer_eq_wmean`), so that
`ω_μ(A_N)/μ` is bounded above and below in terms of `‖A_N‖` (`wall_finite_upper`,
`wall_finite_lower`), for every truncation level `Y₀` and every `κ ≥ 0`.
-/
noncomputable section
open Matrix Finset Real
namespace Kpz.Experiment
open Kpz.Lax

variable {d : ℕ} [NeZero d]

lemma halfSign_sum (N : ℕ) : ∑ i, halfSign N i = 0 := by
  unfold halfSign
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < N then (1 : ℝ) else -1) (2 * N), Finset.sum_ite,
    Finset.sum_const, Finset.sum_const]
  have h1 : (range (2 * N)).filter (fun i => i < N) = range N := by
    ext i; simp; omega
  have h2 : ((range (2 * N)).filter (fun i => ¬ i < N)).card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := range (2 * N)) (fun i => i < N)
    rw [h1, Finset.card_range, Finset.card_range] at h
    omega
  rw [h1, h2, Finset.card_range]
  simp

lemma halfSign_sgn (N : ℕ) (i : Fin (2 * N)) : halfSign N i = 1 ∨ halfSign N i = -1 := by
  unfold halfSign
  split_ifs <;> simp

lemma colSum_halfSign (y : Fin d → ℝ) (N : ℕ) (σ : Cfg d (2 * N)) :
    colSum y (halfSign N) σ = 2 * colSum y (leftW N) σ - ∑ i, y (σ i) := by
  unfold colSum halfSign leftW
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The data of the tilted estimate for the open chain on `Λ_N`. -/
theorem wallData_spin {y : Fin d → ℝ} (hy0 : ∑ c, y c = 0) {Y : ℝ} (hY0 : 0 < Y)
    (hY : ∀ c, |y c| ≤ Y) {μ : ℝ} (hμ : μ ≠ 0) (hμY : |μ| * Y ≤ 1 / 2) {N : ℕ} (hN : 0 < N)
    (t : ℝ) : WallData (spinUnitary d (2 * N) (-t)) y Y μ (halfSign N) where
  left := Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary (d := d) (L := 2 * N) (-t))
  right := Unitary.mul_star_self_of_mem (spinUnitary_mem_unitary (d := d) (L := 2 * N) (-t))
  cons := fun f _ _ hw => spin_colour_conserved (2 * N) (-t) f hw
  y0 := hy0
  Ypos := hY0
  yY := hY
  μ0 := hμ
  μY := hμY
  sgn := halfSign_sgn N
  s0 := halfSign_sum N
  Lpos := by omega

/-- By conservation of the total colour, `½ Σ_x s_x (y(σ_x) - y(ρ_x))` is the transfer
`Q_L(σ) - Q_L(ρ)` (proof of thm:wall). -/
lemma tiltJ_eq (y : Fin d → ℝ) (N : ℕ) (t : ℝ) {x : Cfg d (2 * N) × Cfg d (2 * N)}
    (hx : pairW (spinUnitary d (2 * N) (-t)) x ≠ 0) :
    tiltJ y (halfSign N) x = colSum y (leftW N) x.1 - colSum y (leftW N) x.2 := by
  unfold tiltJ
  rw [colSum_halfSign, colSum_halfSign, spin_colour_conserved (2 * N) (-t) y hx]
  ring

/-- `ω_μ(A_N) = E_0[L J]` (proof of thm:wall). -/
theorem wallTraceTransfer_eq_wmean {q G : Matrix (Fin d) (Fin d) ℂ} (hG : G * Gᴴ = 1)
    {y : Fin d → ℝ} (hy : G * q * Gᴴ = diagonal fun c => (y c : ℂ)) (N : ℕ) (t μ : ℝ) :
    wallTraceTransfer q N t μ = wmean (pairW (spinUnitary d (2 * N) (-t)))
      (fun x => wallL y μ (halfSign N) x.1 * tiltJ y (halfSign N) x) := by
  rw [wallTraceTransfer_colour hG hy]
  refine ((wmean_pairW _ (fun x : Cfg d (2 * N) × Cfg d (2 * N) => wallL y μ (halfSign N) x.1 *
    (colSum y (leftW N) x.1 - colSum y (leftW N) x.2))).symm).trans ?_
  exact wmean_congr_ae fun x hx => by rw [tiltJ_eq y N t hx]

/-- `E_0 J² = ‖A_N‖²` (proof of thm:wall). -/
theorem wmean_tiltJ_sq {q G : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (hG : G * Gᴴ = 1)
    {y : Fin d → ℝ} (hy : G * q * Gᴴ = diagonal fun c => (y c : ℂ)) {N : ℕ} (hN : 0 < N)
    (t : ℝ) :
    wmean (pairW (spinUnitary d (2 * N) (-t))) (fun x => tiltJ y (halfSign N) x ^ 2) =
      ‖finiteBondTransfer q (1 - (N : ℤ)) (2 * N) t‖ ^ 2 := by
  have h1 := finiteTransferLaw_second hH N hN t
  rw [finiteTransferLaw_colour hH hG hy, integral_twoLaw] at h1
  rw [finiteBondTransfer_eq]
  rw [← h1]
  refine (wmean_congr_ae (g := fun x => (colSum y (leftW N) x.1 - colSum y (leftW N) x.2) ^ 2)
    fun x hx => by rw [tiltJ_eq y N t hx]).trans ?_
  rw [wmean_pairW]
  rfl

section Bounds
variable {q G : Matrix (Fin d) (Fin d) ℂ} {y : Fin d → ℝ} {Y μ : ℝ} {N : ℕ}

/-- **Upper bound for `ω_μ(A_N)/μ`** (proof of thm:wall). -/
theorem wall_finite_upper (hH : qᴴ = q) (hG : G * Gᴴ = 1)
    (hy : G * q * Gᴴ = diagonal fun c => (y c : ℂ)) (hy0 : ∑ c, y c = 0) (hY0 : 0 < Y)
    (hY : ∀ c, |y c| ≤ Y) (hμ : μ ≠ 0) (hμY : |μ| * Y ≤ 1 / 2) (hN : 0 < N) (t : ℝ)
    {Y₀ κ : ℝ} (hκ : 0 ≤ κ) :
    wallTraceTransfer q N t μ / μ ≤
      exp (2 * |μ| * Y₀) * (‖finiteBondTransfer q (1 - (N : ℤ)) (2 * N) t‖ +
          8 * μ ^ 2 * Y ^ 3 * Real.sqrt ((2 * N : ℕ) : ℝ)) ^ 2 +
        (2 * ((2 * N : ℕ) : ℝ) * Y) ^ 2 * (exp (-(κ * Y₀)) *
          (2 * exp (4 * (2 * |μ| + κ) ^ 2 * (2 * Y ^ 2 * ((2 * N : ℕ) : ℝ))))) +
        exp (4 * μ ^ 2 * Y ^ 2 * ((2 * N : ℕ) : ℝ)) *
          (8 * μ ^ 2 * Y ^ 3 * Real.sqrt ((2 * N : ℕ) : ℝ)) / |μ| := by
  have h := (wallData_spin hy0 hY0 hY hμ hμY hN t).upper (Y₀ := Y₀) hκ
  rw [← wallTraceTransfer_eq_wmean hG hy, wmean_tiltJ_sq hH hG hy hN,
    Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- **Lower bound for `ω_μ(A_N)/μ`** (proof of thm:wall). -/
theorem wall_finite_lower (hH : qᴴ = q) (hG : G * Gᴴ = 1)
    (hy : G * q * Gᴴ = diagonal fun c => (y c : ℂ)) (hy0 : ∑ c, y c = 0) (hY0 : 0 < Y)
    (hY : ∀ c, |y c| ≤ Y) (hμ : μ ≠ 0) (hμY : |μ| * Y ≤ 1 / 2) (hN : 0 < N) (t : ℝ)
    {Y₀ κ : ℝ} (hκ : 0 ≤ κ) :
    exp (-(2 * ((2 * N : ℕ) : ℝ) * μ ^ 2 * Y ^ 2) - 2 * |μ| * Y₀) *
        ((max (‖finiteBondTransfer q (1 - (N : ℤ)) (2 * N) t‖ -
            8 * μ ^ 2 * Y ^ 3 * Real.sqrt ((2 * N : ℕ) : ℝ)) 0) ^ 2 -
          (2 * ((2 * N : ℕ) : ℝ) * Y) ^ 2 * (exp (-(κ * Y₀)) *
            (2 * exp (4 * κ ^ 2 * (2 * Y ^ 2 * ((2 * N : ℕ) : ℝ)))))) -
        exp (4 * μ ^ 2 * Y ^ 2 * ((2 * N : ℕ) : ℝ)) *
          (8 * μ ^ 2 * Y ^ 3 * Real.sqrt ((2 * N : ℕ) : ℝ)) / |μ| ≤
      wallTraceTransfer q N t μ / μ := by
  have h := (wallData_spin hy0 hY0 hY hμ hμY hN t).lower (Y₀ := Y₀) hκ
  rw [← wallTraceTransfer_eq_wmean hG hy, wmean_tiltJ_sq hH hG hy hN,
    Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end Bounds

end Kpz.Experiment
