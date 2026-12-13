import Gacs.CrossDrift
import Gacs.SpinEntries

/-!
# Switching of the measured square torus under a static Hamiltonian

Take north-east-centre updates at unit rate and add a Hamiltonian of
strength `h` times a sum of `m` Pauli strings, one on each cross at a
centre `(i,-i)`. The microscopic equation is the exponential of the full
density-matrix generator. On the inverse-rate scale the entire readout
approaches the distribution of a symmetric two-state chain, with an
explicit error for every `m ≥ 2`.
-/

open Filter Topology Real

noncomputable section

namespace Gacs.Readout.Square

variable {m : ℕ} [NeZero m] {h t u : ℝ}

theorem returns (hm : 2 ≤ m) (b : Bool) :
    (spins m).model.Returns (ordered m b) (ordered m (!b)) (36*m) := by
  refine ⟨(spins m).steady (fixed b), (spins m).quiet (fixed b), ?_⟩
  intro i
  have he : (spins m).model.flip i (ordered m b) = seed i (!b) := by
    unfold seed
    rw [Bool.not_not]
    rfl
  rw [he]
  exact recover hm i (!b)

/-- Exact value of the effective transition rate in the comparison. -/
def switchingRate (m : ℕ) (h : ℝ) := 2 * m * h^2 / (4 * (m:ℝ) - 4)

def switchProbability (u : ℝ) := (1 - Real.exp (-2*u))/2

/-- Joint distribution in the computational basis at the end of the run. -/
def readout (m : ℕ) [NeZero m] (h t : ℝ) (b : Bool) : Vec (Config (Cell m)) :=
  Spins.diagonal (evolution ((spins m).lindblad h) (atom (ordered m b,ordered m b)) t)

def target (m : ℕ) [NeZero m] (u : ℝ) (b : Bool) : Vec (Config (Cell m)) :=
  blend (atom (ordered m b)) (atom (ordered m (!b))) (switchProbability u)

omit [NeZero m] in
theorem rate_le (hm : 2 ≤ m) (h : ℝ) : switchingRate m h ≤ h^2 := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [switchingRate, div_le_iff₀ (by linarith : 0 < 4 * (m:ℝ) - 4)]
  rw [mul_comm (h^2)]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

omit [NeZero m] in
theorem rate_positive (hm : 2 ≤ m) (hh : 0 < h) : 0 < switchingRate m h := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  exact div_pos (by positivity) (by linarith)

theorem switching (hm : 2 ≤ m) (hh : 0 ≤ h)
    (hs : 16 * (m:ℝ) * h^2 ≤ 1) (ht : 0 ≤ t) (b : Bool) :
    (∑ a, ‖readout m h t b a - target m (switchingRate m h*t) b a‖) ≤
      3 * (switchingRate m h * (4 + 72*m)) * Real.exp (4*switchingRate m h*t) := by
  have he := (spins m).switching (b := true) hh (reads hm)
    (by rw [ZMod.card]; exact hs) (returns hm b)
    (by simpa using returns hm (!b)) ht
  have h₁ : chance true (switchingRate m h) t = switchProbability (switchingRate m h*t) := by
    simp [chance, factor, switchProbability, mul_assoc]
  rw [show 72*(m:ℝ) = 2 * (36 * m) by ring]
  unfold readout target
  rw [← h₁]
  simpa only [ZMod.card, rate, switchingRate] using he

/-- Bound on the whole diagonal on the inverse-rate time scale. -/
theorem scaled (hm : 2 ≤ m) (hh : 0 < h)
    (hs : 16 * (m:ℝ) * h^2 ≤ 1) (hu : 0 ≤ u) (b : Bool) :
    (∑ a, ‖readout m h (u/switchingRate m h) b a - target m u b a‖) ≤
      228 * (m*h^2) * Real.exp (4*u) := by
  have hp := rate_positive hm hh
  have he := switching hm hh.le hs (div_nonneg hu hp.le) b
  rw [mul_div_cancel₀ _ hp.ne', mul_assoc 4, mul_div_cancel₀ _ hp.ne'] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ 3 * (h^2 * (76 * m)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (rate_le hm h) (by linarith) (by positivity) (sq_nonneg _)
    _ = _ := by ring

theorem ordered_inj (m : ℕ) [NeZero m] (b : Bool) : ordered m b ≠ ordered m (!b) := by
  intro he
  have hx := congrFun he (0,0)
  simp [ordered] at hx

theorem target_switched (m : ℕ) [NeZero m] (u : ℝ) (b : Bool) :
    target m u b (ordered m (!b)) = (switchProbability u : ℂ) := by
  simp [target,blend,atom,Ne.symm (ordered_inj m b)]

theorem switched (hm : 2 ≤ m) (hh : 0 < h)
    (hs : 16 * (m:ℝ) * h^2 ≤ 1) (hu : 0 ≤ u) (b : Bool) :
    ‖readout m h (u/switchingRate m h) b (ordered m (!b)) - (switchProbability u:ℂ)‖ ≤
      228 * (m*h^2) * Real.exp (4*u) := by
  rw [← target_switched m u b]
  exact (Finset.single_le_sum
    (f := fun a => ‖readout m h (u/switchingRate m h) b a - target m u b a‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)).trans (scaled hm hh hs hu b)


/-- There is no finite-time restriction in `scaled`. Letting the side and
strength vary gives the switching law for every sequence with `m h² → 0`. -/
theorem switching_limit (M : ℕ → ℕ) [∀ n, NeZero (M n)] (H : ℕ → ℝ)
    (hm : ∀ n, 2 ≤ M n) (hh : ∀ n, 0 < H n)
    (hs : Tendsto (fun n => M n * H n ^ 2) atTop (𝓝 0))
    (hu : 0 ≤ u) (b : Bool) :
    Tendsto (fun n => ∑ a, ‖readout (M n) (H n) (u / switchingRate (M n) (H n)) b a -
      target (M n) u b a‖) atTop (𝓝 0) := by
  have he := (hs.const_mul (228:ℝ)).mul_const (Real.exp (4*u))
  rw [mul_zero,zero_mul] at he
  apply squeeze_zero' (Eventually.of_forall (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))
    _ he
  filter_upwards [hs.eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with n hn
  change M n * H n ^ 2 < (1:ℝ)/16 at hn
  exact scaled (hm n) (hh n) (by linarith) hu b

def amplitude (p c : ℝ) (m : ℕ) := c * (m:ℝ) ^ (-p)

/-- For powers above one half the smallness condition on `m h²` follows
from the power itself. -/
theorem power_limit {c p : ℝ} (hc : 0 < c) (hp : 1/2 < p)
    (hu : 0 ≤ u) (b : Bool) :
    Tendsto (fun n : ℕ => ∑ a, ‖readout (n+2) (amplitude p c (n+2))
      (u / switchingRate (n+2) (amplitude p c (n+2))) b a - target (n+2) u b a‖)
      atTop (𝓝 0) := by
  let M := fun n : ℕ => n+2
  refine switching_limit M (fun n => amplitude p c (M n)) (fun n => by unfold M; omega)
    (fun n => by unfold M amplitude; positivity) ?_ hu b
  have hm : Tendsto (fun n => (M n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (f := fun n : ℕ => n) (fun n => by unfold M; omega) tendsto_id)
  have he := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2*p-1)).comp hm).const_mul (c^2)
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with n
  have h₁ : 0 < (M n:ℝ) := by unfold M; positivity
  change c^2 * (M n:ℝ)^(-(2*p-1)) = _
  rw [show -(2*p-1) = 1+(-p + -p) by ring, Real.rpow_add h₁, Real.rpow_one, Real.rpow_add h₁,
    amplitude]
  ring

end Gacs.Readout.Square
