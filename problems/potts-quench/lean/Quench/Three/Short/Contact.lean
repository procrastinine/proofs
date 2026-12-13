module

public import Quench.Three.Short.Window
public import Quench.Three.Line.Spectrum

/-!
# Continuity of the static quantum coefficient at zero separation

Along any sequence of growing thermal circumferences, the projected
difference is bounded in magnetic units. The comparison errors tend
to zero and a positive power controls all displacements on a shrinking
fraction of the thermal circumference.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ} {N m n j : ℕ} {u a C : ℝ}

open RowSpectrum Modular Window


variable {ι : Type*} {l : Filter ι} {N' L : ι → ℕ} [∀ i, NeZero (N' i)]
  {S : ∀ i, RowSpectrum Colour (N' i)} {β : ι → ℝ}

theorem RowModulus.compare (r : RowModulus f a C) (hC : 0 < C)
    (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N' l atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : ∀ᶠ i in l, |velocity ell*β i-N' i| ≤ 1)
    (hl : Tendsto (fun i => (L i:ℝ)/N' i) l atTop) (e : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∃ E : ι → ℝ, Tendsto E l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ j : ℕ, 2*j ≤ N' i →
        |(Spatial.timeMode e (β i) f 0 0 (L i)).re - (Spatial.timeMode e (β i) f 0 j (L i)).re| /
          magneticMass (S i) f ≤ E i + B*((j:ℝ)/N' i)^a := by
  obtain ⟨K,D,hK,hD,h⟩ := r.temperature hC hf hv
  obtain ⟨d,hd,hh⟩ := magnetic_lower hf hv
  let U (i : ι) := Period.aspect (N' i) (min (L i) (circumference (N' i)))
  have hu : Tendsto U l (𝓝 0) := aspect_vanish (narrower hn hl)
  let err (i : ι) := K*(N' i:ℝ)^(-(79/80:ℝ)) + D*U i*meanSpin normalization f (N' i)
  have he : Tendsto (fun i => err i / magneticMass (S i) f) l (𝓝 0) := by
    have hz := hu.const_mul D
    rw [mul_zero] at hz
    refine negligible hf hv hn ho hK.le hz (.of_forall fun i => ?_)
    have ha : 0 < U i := exp_pos _
    have h₁ := meanSpin_nonneg calibrated f (N' i)
    change |err i| ≤ err i
    exact (abs_of_nonneg (by unfold err;positivity)).le
  have hp := projectionGap_pos
  refine ⟨2*C/projectionGap/d,by positivity,_,by simpa using he.const_mul 2,?_⟩
  filter_upwards [ht,hn.eventually h,hn.eventually hh,hn.eventually square_gap,
    hn.eventually growth_ge,mass_pos hf hv hn ho,hl.eventually (eventually_ge_atTop 2)]
      with i h₀ h₁ h₂ h₃ h₄ hm hL
  intro j hj
  have hn' := NeZero.pos (N' i)
  rw [le_div_iff₀ (by positivity)] at hL
  have h₅ (k : ℕ) (hk : k < N' i) :
      |(Spatial.timeMode e (β i) f 0 k (L i)).re - vacuumMode (S i) f 0 k| ≤ err i :=
    h₁ _ (ho i) _ h₀ _ (by exact_mod_cast hL) e k hk
  have h₆ := r.vacuum (h₃ _) (ho i) h₄ hj
  have h₇ : 2*C/projectionGap*((j:ℝ)/N' i)^a * meanSpin normalization f (N' i) ≤
      (2*C/projectionGap/d*((j:ℝ)/N' i)^a) * magneticMass (S i) f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₂ _ (ho i)) (by positivity))
    exact le_of_eq (by field_simp)
  have h₈ := h₅ j (by omega)
  rw [abs_sub_comm] at h₈
  have hs := (abs_sub_le (Spatial.timeMode e (β i) f 0 0 (L i)).re (vacuumMode (S i) f 0 0)
    (Spatial.timeMode e (β i) f 0 j (L i)).re).trans
      (add_le_add (h₅ 0 hn') ((abs_sub_le _ _ _).trans (add_le_add (h₆.trans h₇) h₈)))
  rw [div_le_iff₀ hm]
  exact hs.trans_eq (by field_simp;ring)

theorem ShortSquare.contact (h : ShortSquare f) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1)
    (hn : Tendsto N' l atTop) (ho : ∀ i, (S i).Orthonormal)
    (ht : ∀ᶠ i in l, |velocity ell*β i-N' i| ≤ 1)
    (hl : Tendsto (fun i => (L i:ℝ)/N' i) l atTop) (e : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ j : ℕ, (j:ℝ) ≤ δ*N' i →
      |((N' i:ℝ) * ((Spatial.timeMode e (β i) f 0 0 (L i)).re -
        (Spatial.timeMode e (β i) f 0 j (L i)).re)) / units (S i) f| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := h.rows hf hv
    (u := 99/100) (a := 1/200) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B,hB,E,hE,hh⟩ := hc.compare hC hf hv hn ho ht hl e
  have hp := mul_pos hε calibration_pos
  have hx : Tendsto (fun δ : ℝ => B*δ^(1/200:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_rpow (by norm_num : (1/200:ℝ) ≠ 0),mul_zero] using
      (h₀.rpow_const (p := (1/200:ℝ)) (.inr (by norm_num))).const_mul B
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/2 :=
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num) : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1/2).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδ',h₀⟩ := (h₁.and (h₂.and (hx.eventually (gt_mem_nhds (half_pos hp))))).exists
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hn.eventually mass_eq_doublet,hh,hE.eventually (gt_mem_nhds (half_pos hp)),
    mass_pos hf hv hn ho] with i hi h₁ h₂ hm
  intro j hj
  have hn' := NeZero.pos (N' i)
  have h₃ : 2*j ≤ N' i := by
    have h' := hj.trans (mul_le_mul_of_nonneg_right hδ'.le (Nat.cast_nonneg _))
    exact_mod_cast (show 2*(j:ℝ) ≤ N' i by linarith)
  have h₄ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    ((div_le_iff₀ (show 0 < (N' i:ℝ) by positivity)).mpr hj)
    (by norm_num : 0 ≤ (1/200:ℝ))) hB.le
  rw [units,← hi,mul_assoc,mul_div_mul_left _ _ (by positivity : (N' i:ℝ) ≠ 0),
    div_mul_eq_div_div,abs_div,abs_div,abs_of_pos calibration_pos,abs_of_pos hm,
    div_le_iff₀ calibration_pos]
  exact (h₁ j h₃).trans (by linarith)

end Quench.Potts.Three.Magnetic
end
