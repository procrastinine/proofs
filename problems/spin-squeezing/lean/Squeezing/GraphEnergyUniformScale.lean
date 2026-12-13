module

public import Squeezing.GraphEnergyUniformLog

@[expose] public section

/-!
# A stiffness set by the initial polarization
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P x y z W : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z₀ δ η D κ : ℝ}
open GraphDynamics Layer.Thermal
open ProductEnergy (rms spinLog)
open WeightedTorque (bracket bracket_norm ad_scale_left)
variable {B : Single} {γ : ℝ}

def reserve (N : ℕ) (p : ℝ) := (2+N*p^2)⁻¹

def reduced (J β κ : ℝ) := (1-κ/(β*J/2))*β

def initialRate (P : Mat N) (p : ℝ) := 1+frob P + Real.log (2+N*p^2)

theorem reserve_pos (N : ℕ) (p : ℝ) : 0 < reserve N p := by unfold reserve; positivity

theorem reserve_one (N : ℕ) (p : ℝ) : reserve N p ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by linarith only [show 0 ≤ N*p^2 by positivity])

theorem reserve_bound (N : ℕ) (m : ℝ) :
    reserve N (2*m)*(1+N*m^2) ≤ 1 := by
  rw [reserve,←div_eq_inv_mul,div_le_one (by positivity)]
  linarith only [show 0 ≤ N*m^2 by positivity]

theorem actual_mass (P : Mat N) (p : ℝ) : 1+frob P ≤ initialRate P p :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith only [show 0 ≤ N*p^2 by positivity]))

theorem actual_one (P : Mat N) (p : ℝ) : 1 ≤ initialRate P p :=
  (le_add_of_nonneg_right (frob_nonneg _)).trans (actual_mass P p)

theorem actual_square (P : Mat N) (p : ℝ) : frob P ≤ initialRate P p^2 := by
  linarith only [sq_nonneg (initialRate P p-1),actual_mass P p,frob_nonneg P]

theorem actual_price (P : Mat N) (p : ℝ) : -Real.log (reserve N p) ≤ initialRate P p := by
  rw [reserve,Real.log_inv,neg_neg,initialRate]
  linarith only [frob_nonneg P]

theorem reduced_eq (hu : 0 < β*J/2) (κ : ℝ) : reduced J β κ * J / 2 = β*J/2-κ := by
  rw [reduced,mul_assoc,mul_div_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hu.ne']

theorem reduced_pos (hβ : 0 < β) (hu : κ < β*J/2) (hk : 0 < κ) :
    0 < reduced J β κ :=
  mul_pos (sub_pos.mpr ((div_lt_one (hk.trans hu)).mpr hu)) hβ

theorem reduced_le (hβ : 0 < β) (hu : 0 < β*J/2) (hk : 0 < κ) :
    reduced J β κ ≤ β := mul_le_of_le_one_left hβ.le (sub_le_self _ (by positivity))

theorem initial_discount (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hp : 0 < m)
    (hn : 0 < N) :
    Discount P J Jz β c m (reduced J β (reserve N (2*m))) (reserve N (2*m))
      (initialRate P (2*m)) := by
  have hv := reserve_one N (2*m)
  have hu := hm.ordered_iff.mp hp
  refine ⟨h,hg,hc,hz,hj,reduced_pos hβ (by linarith only [hv,hu]) (reserve_pos _ _),
    hm,hn,reserve_pos _ _,hv,?_,actual_mass _ _,actual_price _ _⟩
  rw [reduced_eq hm.positive,sub_add_cancel]

end Squeezing.GraphEnergy.Sharp
