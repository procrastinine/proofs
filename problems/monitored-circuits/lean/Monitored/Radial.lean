module

public import Monitored.ArmTransfer
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Summable radial profiles on a cylinder

The summability threshold is one dimensional. In the quadratic
estimate the sum over the two coordinates factors because the
profile is evaluated at their maximum.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

open Filter Topology

structure Decay where
  q : ℕ → ℝ
  pos : ∀ n, 0 ≤ q n
  mono : Antitone q
  summable : Summable q

def Decay.power (C μ : ℝ) (hC : 0 ≤ C) (hμ : 1 < μ) : Decay where
  q n := C / ((n:ℝ)+1)^μ
  pos n := by positivity
  mono := by
    intro m n h
    apply div_le_div_of_nonneg_left hC (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
      (by linarith)
  summable := by
    have ha (n : ℕ) : |(n:ℝ)+1| = (n:ℝ)+1 := abs_of_pos (by positivity)
    simpa only [ha, mul_one_div] using
      ((Real.summable_one_div_nat_add_rpow 1 μ).mpr hμ).mul_left C

namespace Decay

variable (p : Decay) (m : ℕ) {E : Type*} (d : E → E → ℕ)

def kernel : Kernel E := fun h x y => p.q (max h (d x y))

def mass (h : ℕ) := (m:ℝ) * ∑' i, p.q (max h i)

def energy (h : ℕ) := ((m:ℝ) * ∑' i, p.q i) * p.q h

theorem summable_at (h : ℕ) : Summable fun i => p.q (max h i) :=
  p.summable.of_nonneg_of_le (fun _ => p.pos _) fun _ => p.mono (le_max_right _ _)

theorem mass_nonneg (h : ℕ) : 0 ≤ p.mass m h :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => p.pos _)

theorem energy_nonneg (h : ℕ) : 0 ≤ p.energy m h :=
  mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => p.pos _)) (p.pos _)

theorem summable_energy : Summable (p.energy m) :=
  p.summable.mul_left _

theorem mass_limit : Tendsto (p.mass m) atTop (𝓝 0) := by
  have he := tendsto_tsum_of_dominated_convergence
    (f := fun h i => p.q (max h i)) (g := fun _ => 0) p.summable
    (fun i => p.summable.tendsto_atTop_zero.congr' (by
      filter_upwards [eventually_ge_atTop i] with h hh using by rw [max_eq_left hh]))
    (Eventually.of_forall fun h i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (p.pos _)]
      exact p.mono (le_max_right _ _))
  change Tendsto (fun h => (m:ℝ) * ∑' i, p.q (max h i)) atTop (𝓝 0)
  simpa using he.const_mul (m:ℝ)

theorem linear_limit : Tendsto (fun h : ℕ => (h:ℝ) * p.q h) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (p.mass_limit 1)
    (fun n => mul_nonneg (by positivity) (p.pos n))
  intro n
  calc
    _ = ∑ i ∈ range n, p.q (max n i) := by
      rw [sum_congr rfl (g := fun _ => p.q n)
        (fun i hi => by rw [max_eq_left (mem_range.mp hi).le])]
      simp
    _ ≤ _ := by
      simpa [mass] using (p.summable_at n).sum_le_tsum (range n) (fun _ _ => p.pos _)

variable {s : Finset E}

def multiplicity (d : E → E → ℕ) (s : Finset E) (m : ℕ) : Prop :=
  ∀ x ∈ s, ∀ i, (s.filter fun y => d x y = i).card ≤ m

theorem line_sum (hd : multiplicity d s m) {x : E} (hx : x ∈ s)
    {g : ℕ → ℝ} (h : ∀ i, 0 ≤ g i) (h' : Summable g) :
    ∑ y ∈ s, g (d x y) ≤ (m:ℝ) * ∑' i, g i := by
  rw [← sum_fiberwise_of_maps_to' (fun i hi => mem_image_of_mem (d x) hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h'.sum_le_tsum (s.image (d x)) (fun _ _ => h _)) (Nat.cast_nonneg m))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd x hx i) (h i)

theorem mass_bound (hd : multiplicity d s m) (h : ℕ) (x : E) (hx : x ∈ s) :
    ∑ y ∈ s, p.kernel d h x y ≤ p.mass m h :=
  line_sum m d hd hx (fun _ => p.pos _) (p.summable_at h)

theorem energy_bound (hd : multiplicity d s m) (h : ℕ) (x : E) (hx : x ∈ s) :
    ∑ y ∈ s, p.kernel d h x y ^ 2 ≤ p.energy m h := by
  calc
    _ ≤ ∑ y ∈ s, p.q (d x y) * p.q h := by
      refine sum_le_sum fun y _ => ?_
      rw [sq]
      exact mul_le_mul (p.mono (le_max_right _ _)) (p.mono (le_max_left _ _))
        (p.pos _) (p.pos _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (line_sum m d hd hx p.pos p.summable) (p.pos _)

end Decay

end Monitored.Row
