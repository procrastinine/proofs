import Kpz.Profile.WaveAbelBrillouin
import Kpz.Profile.WaveStripProjection

/-!
# Conditional translation density of a tracial vector

The binomial moments can be read directly from the tracial Hilbert
space by iterating the mean of translation and the identity. In the
spectral representation they are moments of the conditional square
norm, so the Abel bound applies without any pointwise convergence
assumption on the original Fourier series.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}

def averageShift (v : Hs d) := (1/2:ℂ) • (v + Sh (-1) v)

def averaged (v : Hs d) : ℕ → Hs d
  | 0 => v
  | n+1 => averageShift (averaged v n)

namespace ChargeSpectrum

variable {D : ChargeSpectrum q κ}

lemma average_mem {x : Hs d} (hx : x ∈ D.space) :
    averageShift x ∈ D.space :=
  D.space.smul_mem _ (D.space.add_mem hx (D.shift _ hx))

lemma averaged_mem {x : Hs d} (hx : x ∈ D.space) (n : ℕ) : averaged x n ∈ D.space := by
  induction n with
  | zero => exact hx
  | succ n ih => exact average_mem ih

lemma average_value {x : Hs d} (hx : x ∈ D.space) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (averageShift x) p =
      Abel.mean Abel.phase p.1 * D.coefficient x p := by
  have he : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (Sh (-1) x) p =
      Abel.phase p.1 * D.coefficient x p := by
    rw [D.coefficient_of_mem (D.shift _ hx),D.coefficient_of_mem hx]
    exact D.translate ⟨_,hx⟩
  rw [averageShift,map_smul,map_add]
  filter_upwards [he,Lp.coeFn_add (D.coefficient x) (D.coefficient (Sh (-1) x)),
    Lp.coeFn_smul (1/2:ℂ) (D.coefficient x + D.coefficient (Sh (-1) x))] with p hp ha hs
  rw [hs,Pi.smul_apply,ha,Pi.add_apply,hp,Abel.mean,smul_eq_mul]
  ring

lemma averaged_value {x : Hs d} (hx : x ∈ D.space) (n : ℕ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (averaged x n) p =
      Abel.mean Abel.phase p.1 ^ n * D.coefficient x p := by
  induction n with
  | zero => simp [averaged]
  | succ n ih =>
    filter_upwards [ih,average_value (averaged_mem hx n)] with p hp ha
    rw [averaged,ha,hp,_root_.pow_succ']
    ring

def density (D : ChargeSpectrum q κ) (x : Hs d) (k : ℝ) :=
  ∫ z, ‖D.coefficient x (k,z)‖^2 ∂κ k

theorem density_nonneg (D : ChargeSpectrum q κ) (x : Hs d) (k : ℝ) :
    0 ≤ D.density x k := integral_nonneg fun _ => sq_nonneg _

variable [IsMarkovKernel κ]

lemma density_integrable (D : ChargeSpectrum q κ) (x : Hs d) :
    Integrable (D.density x) brillouin := by
  have hi : Integrable (fun p => ‖D.coefficient x p‖^2) (brillouin ⊗ₘ κ) :=
    MemLp.integrable_norm_pow (p := 2) (by norm_num; exact Lp.memLp _) two_ne_zero
  have h := ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at h
  exact h

lemma density_pair {x y : Hs d} (hy : y ∈ D.space) (g : ℝ → ℂ) (n : ℕ)
    (he : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient y p = (g p.1)^n * D.coefficient x p) :
    Abel.moments brillouin (D.density x) g n = ⟪x,y⟫_ℂ := by
  let a := D.coefficient x
  let b := D.coefficient y
  let f := fun p : ℝ × Ω => (g p.1)^n * ((‖a p‖^2:ℝ):ℂ)
  have he : (fun p => ⟪a p,b p⟫_ℂ) =ᵐ[brillouin ⊗ₘ κ] f := by
    filter_upwards [he] with p hp
    change b p = _ * a p at hp
    change ⟪a p,b p⟫_ℂ = _ * _
    rw [RCLike.inner_apply,hp,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hi := (L2.integrable_inner (𝕜 := ℂ) a b).congr he
  rw [← D.inner_coefficient _ hy,L2.inner_def,integral_congr_ae he,
    Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards with k
  simp only [f,density,a,integral_const_mul]
  congr 1
  exact (integral_ofReal (𝕜 := ℂ)).symm

theorem density_moments {x : Hs d} (hx : x ∈ D.space) (n : ℕ) :
    Abel.moments brillouin (D.density x) (Abel.mean Abel.phase) n =
      ⟪x,averaged x n⟫_ℂ := by
  exact density_pair (averaged_mem hx n) _ n (averaged_value hx n)

theorem density_bound {x : Hs d} (hx : x ∈ D.space)
    {ρ B : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ n, ‖⟪x,averaged x n⟫_ℂ‖ ≤ B/(1+ρ)^n) :
    ∀ᵐ k ∂brillouin, Dk k^2 ≤ ρ → D.density x k ≤ 16*π*B/ρ := by
  refine Abel.brillouin_bound hρ hρ' (D.density_integrable x) (D.density_nonneg x) ?_
  exact fun n => (D.density_moments hx n).symm ▸ hb n

end ChargeSpectrum
end Kpz.Profile.Cut
