module

public import Squeezing.GraphEnergySharpReadout

@[expose] public section

/-!
# Disturbance under the spin measurement

Whenever a matrix takes each input eigenvector to a single output
eigenspace, the measurement channel multiplies each column by a scalar.
The squared displacement of the eigenvalue bounds the norm change.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {U A : Op N} {v : Space N} {x : ℝ}

namespace Readout
variable (r : Readout U)

theorem coeff (hv : U v = (x:ℂ) • v) (i) :
    inner ℂ (r.b i) v = 0 ∨ r.e i = x := by
  by_cases h : inner ℂ (r.b i) v = 0
  · exact Or.inl h
  have hh : inner ℂ (U (r.b i)) v = inner ℂ (r.b i) (U v) := r.symmetric _ _
  rw [r.eigen,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
  exact Or.inr (Complex.ofReal_injective (mul_right_cancel₀ h hh))

theorem act (hv : U v = (x:ℂ) • v) (n : r.record) : r.P n v = (window n x:ℂ) • v := by
  apply r.b.repr.injective
  ext i : 1
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,P,
    Velocity.spectral_coeff,inner_smul_right]
  rcases r.coeff hv i with h|h <;> simp only [h,mul_zero]

theorem supported (hv : U v = (x:ℂ) • v) (hn : v ≠ 0) : grid x ⊆ r.record := by
  by_cases h : ∃ i, r.e i = x
  · obtain ⟨i,rfl⟩ := h
    exact r.covered i
  exfalso
  apply hn
  apply r.b.repr.injective
  ext i : 1
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,inner_zero_right]
  exact (r.coeff hv i).resolve_right fun he => h ⟨i,he⟩

theorem response {y : Fin (2^N) → ℝ}
    (h : ∀ i, U (A (r.b i)) = (y i:ℂ) • A (r.b i)) :
    channel r.P A - A = A * Velocity.spectral r.b
      (fun i => (∑ n ∈ r.record, window n (r.e i) * window n (y i)) - 1) := by
  apply basis_ext r.b
  intro i
  rw [sub_apply,mul_apply_eq_comp,Velocity.spectral_level,map_smul,Complex.ofReal_sub,
    Complex.ofReal_one,sub_smul,one_smul,channel,compress,sum_apply,
    Finset.sum_subtype r.record (fun _ => Iff.rfl)
      (fun n => window n (r.e i) * window n (y i)),Complex.ofReal_sum,Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,r.level,map_smul,map_smul,r.act (h i),
    smul_smul,Complex.ofReal_mul]

theorem shift {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ i, ∃ y : ℝ, U (A (r.b i)) = (y:ℂ) • A (r.b i) ∧ (r.e i-y)^2 ≤ L) :
    ‖channel r.P A - A‖ ≤ ‖A‖*(8*L) := by
  have hv (i) : ∃ y : ℝ, U (A (r.b i)) = (y:ℂ) • A (r.b i) ∧ (r.e i-y)^2 ≤ L ∧
      grid y ⊆ r.record := by
    by_cases hz : A (r.b i) = 0
    · exact ⟨r.e i,by rw [hz,map_zero,smul_zero],by simpa using hl,r.covered i⟩
    obtain ⟨y,hy,hh⟩ := h i
    exact ⟨y,hy,hh,r.supported hy hz⟩
  choose y hy hh hs using hv
  rw [r.response hy]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Velocity.spectral_norm _ (by positivity) fun i =>
    (window_overlap (r.covered i) (hs i)).trans (by gcongr; exact hh i)

end Readout

end Squeezing.GraphEnergy.Sharp
