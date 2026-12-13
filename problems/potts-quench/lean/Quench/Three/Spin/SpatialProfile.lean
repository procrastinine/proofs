module

public import Quench.Three.Spin.Spatial
public import Quench.Kubo.FieldGrid

/-!
# Response to an extended spin profile of arbitrary shape

Continuity and a summable spatial envelope are required only for the
projection onto the detector spin. No sign condition, reflection
symmetry or fixed orientation is required for the preparation.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Thermal MeasureTheory Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {r κ T : ℝ} {L J : ℕ → ℕ} {β Y U : ℕ → ℝ}

theorem profile_quench (hf : ∑ a, f a = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) {g : ℝ → Colour → ℝ}
    (hc : Continuous (fun x => Kubo.spinDot f (g x)))
    {A : ℝ} (hA : 0 ≤ A) (hg : ∀ x, |Kubo.spinDot f (g x)| ≤ A * softWeight x) :
    Tendsto (fun i =>
      deriv (Kubo.spatial (β i) (β i*U i/(2*π)) f (L i)
        (fun d => g (Kubo.siteCoord (velocity ell*β i) d))) 0 /
        deriv (Kubo.release (β i) 0 0 f (L i)) 0)
      atTop (𝓝 (∫ x, Kubo.spinDot f (g x) * pointProfile x₀ (x,T))) := by
  have hN := hβ.const_mul_atTop speed_pos
  have hp := point_pos (by norm_num : 0 < x₀) (by norm_num) (0,0)
  have hm := Kubo.site_riemann hN hl (g := fun x => |Kubo.spinDot f (g x)|) hc.abs hA
    (fun x => by rw [abs_abs];exact hg x)
  refine spatial_limit (F := fun _ => f)
    (g := fun i d => g (Kubo.siteCoord (velocity ell*β i) d)) (fun _ => hf) (fun _ => hv)
    hβ hl hu hm ?_
  refine Kubo.site_riemann hN hl (g := fun x => Kubo.spinDot f (g x) * pointProfile x₀ (x,T))
    (hc.mul ((point_continuous (by norm_num : 0 < x₀) (by norm_num)).comp
    (continuous_id.prodMk continuous_const))) (mul_nonneg hA hp.le) ?_
  intro x
  rw [abs_mul]
  exact (mul_le_mul (hg x) (point_bound (by norm_num) (by norm_num) x T)
    (abs_nonneg _) (mul_nonneg hA (softWeight_pos _).le)).trans_eq (mul_right_comm _ _ _)

theorem polarized_spot (hf : ∑ a, f a = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hj : Tendsto (fun i => 2*π*J i/(velocity ell * β i)) atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 T)) (g : Colour → ℝ) :
    Tendsto (fun i => velocity ell * β i / (2*π) *
      deriv (Kubo.localized (β i) (β i*U i/(2*π)) f g (L i) (J i)) 0 /
        deriv (Kubo.release (β i) 0 0 f (L i)) 0)
      atTop (𝓝 (Kubo.spinDot f g * pointProfile x₀ (r,T))) := by
  refine ((spot_quench hf hv hβ hl hj hu).const_mul (Kubo.spinDot f g)).congr' ?_
  filter_upwards [ring_nonzero hβ hl] with i hn
  let : NeZero (L i) := ⟨hn.ne'⟩
  have h : deriv (Kubo.localized (β i) (β i*U i/(2*π)) f g (L i) (J i)) 0 =
      Kubo.spinDot f g * deriv (Kubo.localized (β i) (β i*U i/(2*π)) f f (L i) (J i)) 0 := by
    have he (v : Colour → ℝ) :
        Kubo.localized (β i) (β i*U i/(2*π)) f v (L i) (J i) =
          Kubo.localized (β i) (β i*U i/(2*π)) f v (L i) (Fin.ofNat (L i) (J i)).val := by
      funext h
      rw [Kubo.localized_eq,Kubo.localized,dite_eq_right hn.ne']
    rw [he g,he f,Kubo.polarization hf hv _ _ g (Fin.ofNat _ _)]
  rw [h]
  ring

end Quench.Potts.Three.Magnetic
end
