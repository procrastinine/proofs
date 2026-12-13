module

public import Quench.Three.Line.Cut
public import Quench.Three.Line.Finite

/-!
# Controlling the two errors at every aspect tending to infinity
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

open Window

variable {ι : Type*} {b : Filter ι} {N L : ι → ℕ} {β : ι → ℝ}
  {S : ∀ i, RowSpectrum Colour (N i)}

theorem aspect_vanish (h : Tendsto (fun i => (L i:ℝ)/N i) b atTop) :
    Tendsto (fun i => Period.aspect (N i) (L i)) b (𝓝 0) := by
  have he := tendsto_exp_atBot.comp
    (h.const_mul_atTop_of_neg (by norm_num : -(1/16:ℝ) < 0))
  have hh := he.const_mul (exp (1/4))
  rw [mul_zero] at hh
  refine hh.congr fun i => ?_
  rw [Function.comp_apply,Period.aspect,← exp_add]
  congr 1
  ring

theorem wide (hn : Tendsto N b atTop) :
    Tendsto (fun i => (circumference (N i):ℝ)/N i) b atTop := by
  have h := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop
    (by norm_num : (0:ℝ) < 64)
  refine tendsto_atTop_mono' b ?_ h
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (by ring_nf;exact le_rfl : 64*log (N i:ℝ)*N i ≤ 64*N i*log (N i))
    (Nat.le_ceil _)

theorem narrower (hn : Tendsto N b atTop) (hl : Tendsto (fun i => (L i:ℝ)/N i) b atTop) :
    Tendsto (fun i => (↑(min (L i) (circumference (N i))):ℝ)/N i) b atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [hl.eventually (eventually_ge_atTop B),
    (wide hn).eventually (eventually_ge_atTop B)] with i hi hj
  rcases le_total (L i) (circumference (N i)) with h|h
  · rw [min_eq_left h];exact hi
  rw [min_eq_right h]
  exact hj

theorem thermal_size (hn : Tendsto N b atTop)
    (ht : ∀ᶠ i in b, |velocity ell * β i-N i| ≤ 1) :
    Tendsto β b atTop :=
  tendsto_atTop.2 fun a =>
    ((hn.eventually (late (eventually_ge_atTop a))).and ht).mono fun _ hi => hi.1 _ hi.2

theorem inside_aspect (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1) (k : ℤ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (S : RowSpectrum Colour M),
      S.Orthonormal → ∀ β : ℝ, 0 ≤ β → |velocity ell*β-M| ≤ 1 →
      ∀ l, 2*M ≤ l → l ≤ circumference M → ∀ e p : ℝ,
      |cutSample e β f k p l M - vacuumSample S f k p| ≤
        16386*(M:ℝ)^(-(79/80:ℝ)) + B * Period.aspect M l * meanSpin normalization f M := by
  obtain ⟨U,hu,h⟩ := central_size
  refine ⟨20*(1+U),by positivity,?_⟩
  filter_upwards [h,square_gap,growth_ge,neutral_pair origin origin (.inl rfl) (.inl rfl) f hf,
    Period.discrete_sum k,Window.size] with M h₁ h₂ h₃ h₄ he hm
  intro _ S ho β hβ ht l hl hL e p
  have hu' := (show (l:ℝ) ≤ circumference M by exact_mod_cast hL).trans hm.2
  exact (abs_sub_le _ (Period.squareSample S f k l p) _).trans
    (add_le_add (he S ho l (by omega) hu' β hβ ht e f hv p)
      (Period.relative (h₂ S) (h₁ S) ho hf (h₄ S) h₃ k hl p))

theorem outside_aspect (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ M : ℕ in atTop, ∀ β : ℝ, |velocity ell*β-M| ≤ 1 →
      ∀ l, ∀ (e : ℝ) (k : ℤ) (p : ℝ),
        |cutSample e β f k p l M - cutSample e β f k p (min l (circumference M)) M| ≤
          B * (M:ℝ)^(-(79/80:ℝ)) := by
  obtain ⟨B,hB,h⟩ := cut_bound hf hv
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [h] with M hm
  intro β ht l e k p
  rcases le_total l (circumference M) with h₁|h₁
  · rw [min_eq_left h₁,sub_self,abs_zero]
    positivity
  rw [min_eq_right h₁]
  refine (abs_sub_le _ (Spatial.coefficient e β f p k / M) _).trans ?_
  rw [abs_sub_comm (Spatial.coefficient e β f p k / M)]
  linarith [hm β ht _ h₁ e k p,hm β ht _ le_rfl e k p]

end Quench.Potts.Three.Magnetic
end
