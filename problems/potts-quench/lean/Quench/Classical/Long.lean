module

public import Quench.Classical.Aspect

/-!
# The joint limit of long cylinders

Projection is uniform as the transverse period and the aspect
ratio diverge together. Keeping a fixed positive fraction of the
transverse period on the short arc suffices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular FK

local notation "γ₀" => (26/25:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {ι : Type*} {l : Filter ι} {N L t s : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {f : Colour → ℝ} {x r θ : ℝ}

omit [∀ i, NeZero (N i)] in
theorem large_sub_aspect (hL : Tendsto (fun i => (L i:ℝ)/N i) l atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/N i) l (𝓝 x)) :
    Tendsto (fun i => ((L i - t i : ℕ):ℝ)/N i) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hL.eventually (eventually_ge_atTop (b+x+1)),ht.eventually
    (gt_mem_nhds (lt_add_one _))] with i h₁ h₂
  have h : (L i:ℝ) ≤ ((L i - t i:ℕ):ℝ) + (t i:ℝ) := by exact_mod_cast (show L i ≤ L i - t i + t i by omega)
  have he := div_le_div_of_nonneg_right h (Nat.cast_nonneg (N i))
  rw [add_div] at he
  linarith

theorem long_factor (hL : Tendsto (fun i => (L i:ℝ)/N i) l atTop) :
    Tendsto (fun i => exp (-(1/4)*((L i-N i:ℕ):ℝ)/N i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => (N i:ℝ)/N i) l (𝓝 1) :=
    tendsto_const_nhds.congr fun i => (div_self (by exact_mod_cast NeZero.ne (N i))).symm
  have he := (large_sub_aspect hL ht).const_mul_atTop_of_neg (by norm_num : -(1/4:ℝ) < 0)
  exact (Real.tendsto_exp_atBot.comp he).congr fun i => by simp only [Function.comp_apply,← mul_div_assoc]

theorem long_period (hL : Tendsto (fun i => (L i:ℝ)/N i) l atTop) :
    ∀ᶠ i in l, N i ≤ L i := by
  filter_upwards [hL.eventually (eventually_ge_atTop 1)] with i hi
  have hp : (0:ℝ) < N i := by exact_mod_cast NeZero.pos (N i)
  exact_mod_cast (one_le_div hp).mp hi

theorem long_size (hn : Tendsto N l atTop) (hL : Tendsto (fun i => (L i:ℝ)/N i) l atTop)
    (S : ∀ i, RowSpectrum Colour (N i)) :
    Tendsto (fun i => (S i).squareSize ell (L i)) l (𝓝 1) := by
  obtain ⟨U,_,hU⟩ := central_size
  have he := (long_factor hL).mul_const U
  rw [zero_mul] at he
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [hn.eventually square_gap,hn.eventually hU,long_period hL] with i h₁ h₂ hm
  rw [Real.dist_eq]
  exact ((h₁ (S i)).exterior_size hm).trans (mul_le_mul_of_nonneg_left (h₂ _) (Real.exp_pos _).le)

theorem axis_mass (hf : ∑ c, f c = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : Tendsto (fun i => (t i:ℝ)/N i) l (𝓝 x)) (hx : 0 < x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, 0 < magneticMass (S i) f ∧
      SpinTorus.axis normalization f (N i) (t i) (N i) ≤ C * magneticMass (S i) f := by
  have h := spin_reference hf hv
  have ha := h.axisBound (n := N) hn one_pos one_pos (.of_forall fun _ => by simp)
    (.of_forall fun _ => by simp)
  obtain ⟨M,hM,hM'⟩ := ha (min (x/2) 1) (x+2) (by positivity) (by positivity)
  obtain ⟨c,hc,hc'⟩ := magnetic_weight hf hv
  refine ⟨M/c,by positivity,?_⟩
  filter_upwards [hM',hn.eventually hc',ht.eventually (lt_mem_nhds (half_lt_self hx)),
    ht.eventually (gt_mem_nhds (lt_add_one _))] with i h₁ h₂ h₃ h₄
  have hp : (0:ℝ) < N i := by exact_mod_cast NeZero.pos (N i)
  have hb := ceiling_pos hf hv γ₀ (NeZero.pos (N i))
  have he : c * ceiling f γ₀ (N i) ≤ magneticMass (S i) f :=
    (le_div_iff₀ hb).mp (h₂ _ (ho i))
  refine ⟨(mul_pos hc hb).trans_le he,?_⟩
  refine (h₁ (t i) (N i) ?_ ?_ ?_).trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ M/c)))
  · exact ((le_div_iff₀ hp).mp ((min_le_left _ _).trans h₃.le))
  · exact mul_le_of_le_one_left hp.le (min_le_right _ _)
  · linarith [(div_lt_iff₀ hp).mp h₄]
  field_simp

theorem long_wave (hf : ∑ c, f c = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal)
    (hL : Tendsto (fun i => (L i:ℝ)/N i) l atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/N i) l (𝓝 (r/(2*π)))) (hr : 0 < r)
    (hs : Tendsto (fun i => (s i:ℝ)/N i) l (𝓝 (θ/(2*π)))) :
    Tendsto (fun i => (S i).wave ell f (t i) (s i) (L i-t i) / (magneticMass (S i) f:ℂ)) l
      (𝓝 (↑(Thermal.cylinder x₀ r θ) : ℂ)) := by
  have h := large_sub_aspect hL ht
  obtain ⟨C,hC,hc⟩ := axis_mass hf hv hn ho ht (by positivity)
  have he := (long_factor h).mul_const C
  rw [zero_mul] at he
  refine Tendsto.congr_dist (wave_primary hf hv hn ho ht hr hs)
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he)
  filter_upwards [hn.eventually square_gap,hn.eventually growth_ge,hc,long_period h]
    with i h₁ h₂ h₃ h₄
  rw [dist_comm,dist_eq_norm,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg h₃.1.le,
    div_le_iff₀ h₃.1,mul_assoc]
  exact ((h₁ _).exterior_wave h₄ (ho i) h₂ _ _ _).trans
    (mul_le_mul_of_nonneg_left h₃.2 (Real.exp_pos _).le)

end Quench.Potts.Three.Magnetic
