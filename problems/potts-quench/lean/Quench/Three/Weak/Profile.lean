module

public import Quench.Three.Weak.Uniform

/-!
# Physical weak releases after preparation by a spin profile
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Thermal
local notation "x₀" => (2/15:ℝ)
variable {B U Z : ℕ → ℝ} {L : ℕ → ℕ} {T z ε : ℝ}

open MeasureTheory

/-- The total absolute field of an integrably bounded continuous profile grows
at most in proportion to the thermal length. -/
theorem profile_size (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    {G : ℝ → Colour → ℝ} (hc : Continuous G)
    {A : ℝ} (hA : 0 ≤ A) (hg : ∀ x, ∑ a, |G x a| ≤ A * softWeight x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
      fieldSize (n := L i) (fun j => G (siteCoord (velocity ell*B i) j)) ≤
      K * fieldLength (B i) := by
  let m (x : ℝ) := ∑ a, |G x a|
  have hm : Continuous m := by unfold m;fun_prop
  have hs := site_riemann (hβ.const_mul_atTop speed_pos) hl hm hA (fun x => by
    unfold m
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))]
    exact hg x)
  refine ⟨|∫ x, m x|+1,by positivity,?_⟩
  filter_upwards [hs.eventually (gt_mem_nhds
    (show ∫ x, m x < |∫ x, m x|+1 by linarith [le_abs_self (∫ x, m x)])),
    hβ.eventually (eventually_gt_atTop 0)] with i hi h₁
  rw [mul_comm _ (fieldLength _)]
  exact (inv_mul_le_iff₀ (fieldLength_pos h₁)).mp hi.le

/-- The actual release, divided by the applied dimensionless amplitude,
in a joint limit of low temperature, large volume and weak preparation. -/
theorem weak_profile_quench (hf : ∑ a, f a = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto B atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) (hz : Tendsto Z atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, Z i ≠ 0)
    {G : ℝ → Colour → ℝ} (hc : Continuous G) (hg : ∀ x, ∑ a, G x a = 0)
    {A : ℝ} (hA : 0 ≤ A) (hG : ∀ x, ∑ a, |G x a| ≤ A * softWeight x) :
    Tendsto (fun i => weakReading (B i) (U i) f (L i)
      (fun d => G (siteCoord (velocity ell*B i) d)) (Z i) / Z i)
      atTop (𝓝 (∫ x, spinDot f (G x) * pointProfile x₀ (x,T))) := by
  obtain ⟨K,hk,hh⟩ := profile_size hβ hl hc hA hG
  refine weak_limit hβ hl hu hz hne (F := fun _ => f)
    (G := fun i j => G (siteCoord (velocity ell*B i) j))
    (fun _ => hf) (fun _ => hv) (fun _ _ => hg _) hk hh ?_
  have hp := point_pos (by norm_num : 0 < x₀) (by norm_num) (0,0)
  have hm : Continuous (fun x => spinDot f (G x)) := by unfold spinDot;fun_prop
  refine site_riemann (hβ.const_mul_atTop speed_pos) hl
    (g := fun x => spinDot f (G x) * pointProfile x₀ (x,T))
    (hm.mul ((point_continuous (by norm_num : 0 < x₀) (by norm_num)).comp
    (continuous_id.prodMk continuous_const))) (A := 2*A*pointProfile x₀ (0,0)) (by positivity) ?_
  intro x
  rw [abs_mul]
  refine (mul_le_mul ((projection_size hv _).trans (mul_le_mul_of_nonneg_left (hG x)
    (by norm_num))) (point_bound (by norm_num) (by norm_num) _ _) (abs_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg hA (softWeight_pos _).le))).trans_eq ?_
  ring

end Quench.Potts.Three.Magnetic
end
