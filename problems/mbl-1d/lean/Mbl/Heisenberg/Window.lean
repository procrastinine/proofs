module

public import Mbl.Heisenberg.Control
public import Mbl.Heisenberg.Rotation.Short

/-!
# Transport on a disorder-dependent time interval

These estimates start directly from the microscopic Hamiltonian.
Each choice of length in the stated range gives a time bound, and
the random constants can be chosen simultaneously at these lengths.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Filter Finset
open scoped Topology

open Real (log exp)

namespace Window

/-- Maximum time at the indicated length. -/
def duration (W : ℝ) (l : ℕ) : ℝ := exp (log W / 32 * l)

def rate (W : ℝ) : ℝ := exp (-(log W / 4))

def error (W : ℝ) (l : ℕ) : ℝ := exp (-(log W / 16 - 1) * l)

variable {W t T : ℝ} {l : ℕ}

theorem block (hW : 0 < W) (hl : 8 ≤ l) (h : 16 * (l : ℝ) ≤ log W) :
    BlockEstimate W l (exp (-rate W * l)) (error W l * exp (-(l:ℝ))) := by
  intro x
  unfold error rate
  rw [← Real.exp_add,neg_mul, show -(log W / 16-1) * l + -(l:ℝ) = -(log W / 16 * l) by ring]
  exact Rotation.short_interval W x l hW hl h

theorem scale (hl : 8 ≤ l) (h : 16 * (l : ℝ) ≤ log W) :
    exp (rate W * l) ≤ exp 1 ∧ duration W l * error W l ≤ 1 ∧ 16 * exp (-(l:ℝ)) ≤ 1 := by
  have h8 : 8 ≤ (l:ℝ) := by exact_mod_cast hl
  refine ⟨?_,?_,?_⟩
  · rw [Real.exp_le_exp,rate,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (log W / 4)]
  · rw [duration,error,← Real.exp_add,Real.exp_le_one_iff]
    nlinarith
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have he : 4 ≤ exp (l/2 : ℝ) := by linarith [Real.add_one_le_exp ((l:ℝ)/2)]
    rw [one_mul,show (l:ℝ) = l/2 + l/2 by ring, Real.exp_add]
    nlinarith

theorem moment (hW : 0 < W) (hl : 8 ≤ l) (h : 16 * (l : ℝ) ≤ log W)
    (ht : |t| ≤ duration W l) :
    secondMoment W t ≤ 240 * cubicBudget * (2*(exp 1+1))^3 * (l:ℝ)^6 := by
  have hp : 1 ≤ (l:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega))
  have hs := scale hl h
  have hc : cost l (rate W) (error W l) t ≤ 2*(exp 1+1) * (l:ℝ)^2 := by
    unfold cost
    have he : |t| * error W l ≤ 1 := (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans hs.2.1
    linarith [mul_le_mul_of_nonneg_left hs.1 (sq_nonneg (l:ℝ))]
  refine ((block hW hl h).line (by omega) (Real.exp_pos _) (Real.exp_pos _).le t).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cost_pos _ _ _ (Real.exp_pos _).le).le hc 3)
    (mul_nonneg (by norm_num) cubicBudget_pos.le)).trans_eq ?_
  ring

theorem wall (hW : 0 < W) (x : ℤ) :
    ∃ K : (ℤ → ℝ) → ℝ, ExpMoment K ∧
      ∀ᵐ ω ∂disorder, ∀ l : ℕ, 8 ≤ l → 16 * (l:ℝ) ≤ log W → ∀ t, |t| ≤ duration W l →
        WallBound W ω x t (K ω * (l:ℝ)^2) := by
  obtain ⟨Y,hY,hs⟩ := search_right (P := fun l => 16 * (l:ℝ) ≤ log W)
    (ε := error W) (b := rate W) (Real.exp_pos _) (by norm_num : 0 < 8)
    (fun _ _ _ => (Real.exp_pos _).le) (fun _ => block hW) x
  refine ⟨_, hY.scale (by positivity : 0 < 2*exp 1), ?_⟩
  filter_upwards [hs] with ω hω
  intro l hl h t ht
  refine wall_of_near (hω l hl h) ?_
  have ha := scale hl h
  have ht' : |t| * error W l ≤ 1 := (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans ha.2.1
  have hp : 1 ≤ (l:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega))
  have hn : 0 ≤ (Y ω:ℝ) * (l:ℝ)^2 := by positivity
  linarith [mul_le_mul_of_nonneg_left ha.1 hn, mul_le_mul_of_nonneg_left ht' (Real.exp_pos 1).le,
    mul_le_mul_of_nonneg_left hp (Real.exp_pos 1).le, Real.exp_pos 1]

theorem memory (hW : 0 < W) :
    ∀ᵐ ω ∂disorder, ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, 8 ≤ l → 16 * (l:ℝ) ≤ log W →
      ∀ T, 1 ≤ T → T ≤ duration W l →
        B / (l:ℝ)^4 ≤ Mbl.Counting.triangular (lineCorr W ω 0 0) T := by
  filter_upwards [search_pair (P := fun l => 16 * (l:ℝ) ≤ log W)
    (ε := fun l => error W l * exp (-(l:ℝ))) (b := rate W) (Real.exp_pos _)
    (by norm_num : 0 < 8) (fun _ => block hW)] with ω hω
  obtain ⟨K,hK,hs⟩ := hω
  let D := 2 * K * exp 1 + 1
  have hk : 0 < K := by linarith
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(1/2)^2 / (4 * D^2),by positivity,?_⟩
  intro l hl h T hT ht
  obtain ⟨x,y,hx,hy,hx',hy',hnear⟩ := hs l hl h
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  have ha := scale hl h
  have hm : (y:ℝ) - x + 2*l ≤ D * (l:ℝ)^2 := by
    unfold D
    linarith [mul_le_mul_of_nonneg_left ha.1 (show 0 ≤ K*(l:ℝ)^2 by positivity),
      le_self_pow₀ hl' (by norm_num : (2:ℕ) ≠ 0)]
  have hc (t) : Tendsto (fun n => Thermal.finite (box n) W ω 0 t) atTop
      (𝓝 (lineCorr W ω 0 0 t)) := by
    simpa only [Thermal.finite_zero,Function.comp_def] using (finiteCorr_tendsto W ω 0 0 t).comp box_tendsto
  rw [div_div,show 4 * D^2 * (l:ℝ)^4 = 4 * (D * (l:ℝ)^2)^2 by ring]
  refine Thermal.limit_memory (d := 2 * (error W l * exp (-(l:ℝ)))) hc ?_
    (by norm_num) (by positivity) (by linarith) ?_
  · filter_upwards [hnear] with n hn
    exact Thermal.paired_trial hn.1 hn.2 (by omega) hm (fun _ _ hD _ hE _ =>
      Thermal.overlap_zero_at W ω (by simp [box]) (by omega) (by omega) hD hE)
  · have ht' : T * error W l ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans ha.2.1
    linarith [mul_le_mul_of_nonneg_right ht' (Real.exp_pos (-(l:ℝ))).le, ha.2.2]

/-- Taking the largest allowed integer length yields a time at least
exp((log W)² / 1024). -/
theorem available (h : 128 ≤ log W) :
    ∃ l : ℕ, 8 ≤ l ∧ 16 * (l:ℝ) ≤ log W ∧ exp ((log W)^2/1024) ≤ duration W l := by
  refine ⟨⌊log W / 16⌋₊,Nat.le_floor (by push_cast; linarith),?_,?_⟩
  · linarith [Nat.floor_le (by linarith : 0 ≤ log W / 16)]
  · rw [duration,Real.exp_le_exp]
    have ht := Nat.lt_floor_add_one (log W / 16)
    nlinarith [mul_nonneg (show 0 ≤ log W by linarith)
      (show 0 ≤ (⌊log W / 16⌋₊:ℝ) - log W/32 by linarith)]

end Window

end Mbl.Heisenberg
