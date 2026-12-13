module

public import Squeezing.WeakAxisMinimum

@[expose] public section

/-!
# From the two ladder comparisons to the measured magnetization and covariance

Both the fitted shear and the square root of the remaining variance
are Lipschitz in the measured spin vector. This keeps the comparison
accurate when the two large terms in the determinant nearly cancel.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


open ProductEnergy (raising)
open Complex (I)
variable {N m : ℕ} {G F : Op N} {e s τ : ℝ}

def tolerance (m : ℕ) (s e : ℝ) := 2*e*(1+s/scale m)

structure Readout (ρ : Op (m+2)) (s e : ℝ) : Prop where
  compare : Comparison ρ s 0 (tolerance m s e)
  contrast : |magnetization ρ - polarization m 1 (s/particles m)| ≤
    tolerance m s e / Real.sqrt (particles m)

theorem two_axes (hh : ∀ T : Op N, ladder T →
    ‖(translate G T τ - translate F T τ) (plusX N)‖ ≤ e) :
    ‖(translate G (jx N) τ - translate F (jx N) τ) (plusX N)‖ ≤ e ∧
    ‖(translate G (jy N) τ - translate F (jy N) τ) (plusX N)‖ ≤ e := by
  let D (T : Op N) := (translate G T τ - translate F T τ) (plusX N)
  have he (B : Op N) : translate B (raising N) τ =
      translate B (jx N) τ + I • translate B (jy N) τ := by
    simp only [translate,raising,mul_add,add_mul,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul]
  have hx : D (raising N) + D (star (raising N)) = (2:ℂ) • D (jx N) := by
    simp only [D,he,adjoint_raising,translate_sub,translate_smul,sub_apply,add_apply,smul_apply]
    module
  have hy : D (raising N) - D (star (raising N)) = ((2:ℂ)*I) • D (jy N) := by
    simp only [D,he,adjoint_raising,translate_sub,translate_smul,sub_apply,add_apply,smul_apply]
    module
  have hu := hh _ (Or.inl rfl)
  have hd := hh _ (Or.inr rfl)
  have h₁ := (norm_add_le (D (raising N)) (D (star (raising N)))).trans (add_le_add hu hd)
  have h₂ := (norm_sub_le (D (raising N)) (D (star (raising N)))).trans (add_le_add hu hd)
  rw [hx,norm_smul,Complex.norm_ofNat] at h₁
  rw [hy,norm_smul,norm_mul,Complex.norm_I,Complex.norm_ofNat] at h₂
  change ‖D (jx N)‖ ≤ e ∧ ‖D (jy N)‖ ≤ e
  constructor <;> linarith only [h₁,h₂]

theorem readout {G : Op (m+2)} {a : ℝ} (hG : G.toLinearMap.IsSymmetric)
    (hc : Commute G (jz (m+2))) (hp : ∀ v, allX (m+2) (G v) = G (allX (m+2) v))
    (hh : ∀ T : Op (m+2), ladder T →
      ‖(translate G T τ - translate (ideal (m+2) a) T τ) (plusX (m+2))‖ ≤
        e*Real.sqrt (particles m)*(1 + (a*τ/2)/scale m)) :
    Readout (quench G τ) (a*τ/2) e := by
  have hi := ideal_symmetric (m+2) a
  have hm := state_moments m (a*τ/2/particles m)
  rw [←ideal_quench] at hm
  have hn := size_pos m
  have hs := Real.sqrt_pos.mpr hn
  have he : ((m+2:ℕ):ℝ) = particles m := by simp [particles]
  obtain ⟨hx,hy⟩ := two_axes hh
  constructor
  · refine Comparison.of_vectors (quench_centered hG hc hp τ) (normalized (jz (m+2)))
      (normalized (translate G (jy (m+2)) τ))
      (normalized (translate (ideal (m+2) a) (jy (m+2)) τ)) 0 (normalized_charge hG hc τ)
      (normalized_square hG (conjugate_symmetric _) _) (normalized_cross hG hc τ) ?_ ?_
      (by simp [fit]) (by simp [fit]) (by simp) ?_
    · exact (normalized_square hi (conjugate_symmetric _) _).trans hm.2.1
    · exact (normalized_cross hi (ideal_charge _ _) _).trans hm.2.2.1
    rw [add_zero,normalized_distance,he]
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
    rw [tolerance]
    field_simp
  · rw [←hm.1]
    refine (contrast_distance G _ τ).trans ?_
    rw [he]
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
    rw [tolerance]
    field_simp
    rw [Real.sq_sqrt hn.le,mul_comm e (particles m)]

theorem Protocol.readout (p : Protocol n H a δ) :
    ∀ᶠ k in atTop, ∀ τ : ℝ, 0 ≤ τ → Readout (quench (H k) τ) (a k*τ/2) (δ k) := by
  filter_upwards [p.symmetric,p.charge,p.reflection,p.action] with k hk hc hp hh τ ht
  exact Minimum.readout hk hc hp (hh τ ht)

end Minimum
end Squeezing.WeakAxis
