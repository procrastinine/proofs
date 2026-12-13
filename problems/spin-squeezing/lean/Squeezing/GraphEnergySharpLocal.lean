module

public import Squeezing.GraphEnergySharpSpin
public import Squeezing.GraphEnergyMeanLocal

@[expose] public section

/-!
# Disturbance of quadratic Hamiltonians

The norm cost is independent of volume for any matrix with bounded absolute
row sums. The two factors in a bond may refer to different axes.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {A B : Single} {G H σ : Op N} {D E M : ℝ} {T x y z : Mat N}
  {v : Fin N → ℝ} {ι : Type} [Fintype ι] {P : ι → Op N}

def bilinear (A B : Single) (T : Mat N) :=
  ∑ i, ∑ j, (T i j:ℂ) • (site A i * site B j)

/-- A uniform upper bound on the norm disturbance under the spin measurements. -/
def Cost (G : Op N) (D : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] ⦃P : ι → Op N⦄ ⦃v : Fin N → ℝ⦄,
    Localized P v → ‖channel P G - G‖ ≤ D * ∑ i, v i ^ 2

theorem Cost.mean_le (h : Cost G D) (d : Density σ)
    (hp : Localized P v) :
    mean σ G ≤ mean σ (channel P G) + D * ∑ i, v i ^ 2 := by
  have hh := (abs_le.mp ((mean_norm d _).trans (h hp))).1
  rw [mean_sub] at hh
  linarith only [hh]

theorem Cost.add (hg : Cost G D) (hh : Cost H E) : Cost (G+H) (D+E) := by
  intro ι _ P v hp
  rw [add_mul,channel_add,show channel P G + channel P H - (G + H) =
      (channel P G - G) + (channel P H - H) by abel]
  exact (norm_add_le _ _).trans (add_le_add (hg hp) (hh hp))

theorem Cost.sub (hg : Cost G D) (hh : Cost H E) : Cost (G-H) (D+E) := by
  intro ι _ P v hp
  rw [add_mul,channel_sub,show channel P G - channel P H - (G - H) =
      (channel P G - G) - (channel P H - H) by abel]
  exact (norm_sub_le _ _).trans (add_le_add (hg hp) (hh hp))

theorem op_scale_sub (a : ℂ) (G H : Op N) : a • (G-H) = a • G - a • H := smul_sub a G H

theorem Cost.scale (hg : Cost G D) (a : ℝ) : Cost ((a:ℂ) • G) (|a| *D) := by
  intro ι _ P v hp
  rw [channel_scale,←op_scale_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg hp) (abs_nonneg _)

theorem Cost.scale_pos (hg : Cost G D) (he : 0 ≤ E) : Cost ((E:ℂ) • G) (E*D) := by
  simpa only [abs_of_nonneg he] using hg.scale E

theorem Cost.const (N : ℕ) (a : ℝ) : Cost ((a:ℂ) • (1:Op N)) 0 := by
  intro ι _ P v hp
  rw [channel_scale,hp.unital,sub_self,norm_zero,zero_mul]

theorem Cost.mono (h : Cost G D) (he : D ≤ E) : Cost G E :=
  by intro _ _ _ _ hp; exact (h hp).trans (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem cost_linear (ha : Axis A) {u : Fin N → ℝ} (hu : ∀ i, |u i| ≤ D) :
    Cost (row A u) (4*D) := by
  intro ι _ P v hp
  rw [row,channel_sum,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin N) :
      ‖channel P ((u i:ℂ) • site A i) - (u i:ℂ) • site A i‖ ≤ 4*D*v i^2 := by
    rw [channel_scale,←op_scale_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hp.single ha i) (abs_nonneg _)).trans
      (by linarith only [mul_le_mul_of_nonneg_right (hu i) (sq_nonneg (v i))])
  exact (Finset.sum_le_sum fun i _ => h i).trans (by rw [←Finset.mul_sum])

theorem cost_bilinear (ha : Axis A) (hb : Axis B) (h : Local T M) :
    Cost (bilinear A B T) (8*M) := by
  intro ι _ P v hp
  have hs (i j : Fin N) :
      ‖channel P ((T i j:ℂ) • (site A i * site B j)) -
        (T i j:ℂ) • (site A i * site B j)‖ ≤
          |T i j| *(4*v i^2)+|T j i| *(4*v j^2) := by
    rw [channel_scale,←op_scale_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,h.symm.apply i j]
    linarith only [mul_le_mul_of_nonneg_left (hp.pair ha hb i j) (abs_nonneg (T i j))]
  have hl : (∑ i, ∑ j, |T i j| *(4*v i^2)) ≤ 4*M*∑ i, v i^2 := by
    simp only [←Finset.sum_mul]
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_right (h.row i) (by positivity : 0 ≤ 4*v i^2)
    rw [←Finset.mul_sum,←Finset.mul_sum] at hh
    linarith only [hh]
  simp only [bilinear,channel_sum,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hs i j)).trans ?_)
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => |T j i| *(4*v j^2))]
  linarith only [hl]

theorem cost_component (ha : Axis A) (h : Local T M) : Cost (component A T) (8*M) :=
  cost_bilinear ha ha h

theorem cost_V (hx : Local x M) (hy : Local y M) (hz : Local z M) :
    Cost (V x y z) (24*M) := by
  rw [show 24*M = 8*M+8*M+8*M by ring]
  exact ((cost_component x_axis hx).add (cost_component y_axis hy)).add (cost_component z_axis hz)

end Squeezing.GraphEnergy.Sharp
