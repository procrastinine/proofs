module

public import Quench.Three.Vacuum.Coefficient
public import Quench.Three.Vacuum.Envelope

/-!
# Spatial integration of the projected lattice pair

The discrete bilateral spatial sum is exactly the integral of the
corresponding step function. The uniform envelope controls both the
lattice contact and the two infinite tails. Dominated convergence
then identifies the unnormalized sample at every scaled momentum.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular MeasureTheory

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {p : ι → ℝ}
  {κ γ ζ x : ℝ}

theorem sitePoint_limit (hn : Tendsto n l atTop) (x : ℝ) :
    Tendsto (fun i => sitePoint (n i) x) l (𝓝 x) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hp := h.eventually (eventually_gt_atTop 0)
  have hl : Tendsto (fun i => x - (n i:ℝ)⁻¹) l (𝓝 x) := by
    simpa using tendsto_const_nhds.sub h.inv_tendsto_atTop (a := x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hp.mono fun _ hi => sub_le_iff_le_add.mpr (lt_sitePoint hi x).le)
    (hp.mono fun _ hi => sitePoint_le hi x)

def spatialPair (κ B : ℝ) (k : ℤ) (x : ℝ) :=
  cos (κ*(2*π*x)) * (B / (2*π) *
    Thermal.coefficient (Thermal.cylinder (2/15) (2*π*x)) k.natAbs)

theorem spatialPair_integral (κ B : ℝ) (k : ℤ) :
    (∫ x, spatialPair κ B k x) =
      B / (2*π)^2 * Thermal.sample (Thermal.cylinder (2/15)) κ k.natAbs := by
  let F := fun r => cos (κ*r) * Thermal.coefficient (Thermal.cylinder (2/15) r) k.natAbs
  have he (x) : spatialPair κ B k x = B/(2*π) * F (2*π*x) := by
    unfold spatialPair F
    ring
  simp only [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left F,abs_of_pos (by positivity),
    smul_eq_mul,Thermal.sample,← mul_assoc]
  unfold F
  ring

variable [∀ i, NeZero (n i)] {S : ∀ i, RowSpectrum Colour (n i)}
  {f : Colour → ℝ} {W : ℕ → Weights}

theorem HasTable.site_limit (h : HasTable l S f (fun i => ceiling f γ (n i)) (W 0))
    (hw : Control W (ζ+γ)) (hf : Reference f γ ζ) (hn : Tendsto n l atTop)
    (ho : ∀ i, (S i).Orthonormal) (hp : Tendsto (fun i => p i * n i) l (𝓝 (2*π*κ)))
    (k : ℤ) (hx : x ≠ 0) :
    Tendsto (fun i => cos (p i * site (n i) x) *
      (vacuumMode (S i) f k (site (n i) x).natAbs / ceiling f γ (n i))) l
      (𝓝 (spatialPair κ (W 0 (origin,⟨2,0,0⟩)) k x)) := by
  have hA : ∀ᶠ i in l, 0 < ceiling f γ (n i) :=
    .of_forall fun i => ceiling_pos hf.centred hf.unit γ (NeZero.pos _)
  have ha := hf.axisBound (n := n) hn one_pos one_pos (.of_forall fun i => by simp)
    (.of_forall fun i => by simp)
  have ht : Tendsto (fun i => ((site (n i) x).natAbs:ℝ)/n i) l (𝓝 (|2*π*x|/(2*π))) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),mul_div_cancel_left₀ _ (by positivity)]
    exact (sitePoint_limit hn x).abs.congr fun i => site_abs _ _
  have hr := abs_pos.mpr (mul_ne_zero (by positivity : 2*π ≠ 0) hx)
  have hy := h.coefficient_limit hw hf.positive (by linarith [hf.subcritical]) hn ho hA ha ht hr k
  rw [Thermal.cylinder_abs] at hy
  apply Tendsto.mul _ hy
  have hc := hp.mul (sitePoint_limit hn x)
  rw [show 2*π*κ*x=κ*(2*π*x) by ring] at hc
  refine ((Real.continuous_cos.tendsto _).comp hc).congr fun i => ?_
  have h₀ : (n i:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  simp only [Function.comp_apply,sitePoint]
  congr 1
  field_simp

theorem HasTable.sample_integral [l.IsCountablyGenerated]
    (h : HasTable l S f (fun i => ceiling f γ (n i)) (W 0))
    (hw : Control W (ζ+γ)) (hf : Reference f γ ζ) (hu : ζ+γ < 2)
    (hn : Tendsto n l atTop) (ho : ∀ i, (S i).Orthonormal)
    (hp : Tendsto (fun i => p i * n i) l (𝓝 (2*π*κ))) (k : ℤ) :
    Tendsto (fun i => vacuumSample (S i) f k (p i) / ceiling f γ (n i)) l
      (𝓝 (W 0 (origin,⟨2,0,0⟩) / (2*π)^2 *
        Thermal.sample (Thermal.cylinder (2/15)) κ k.natAbs)) := by
  let G := fun i (j : ℤ) => cos (p i * j) *
    (vacuumMode (S i) f k j.natAbs / ceiling f γ (n i))
  let F := fun i (x : ℝ) => G i (site (n i) x)
  have hm (i) : AEStronglyMeasurable (F i) volume :=
    ((Measurable.of_discrete (f := G i)).comp (site_measurable _)).aestronglyMeasurable
  obtain ⟨C,_,hc⟩ := hf.mode_envelope
  let B := fun x => C * Thermal.axisWeight (2*(ζ+γ-1)) (1/4) x
  have hb : Integrable B := (Thermal.axisWeight_integrable (by linarith :
    2*(ζ+γ-1) < 2) (by norm_num : 0 < (1/4:ℝ))).const_mul _
  have hd : ∀ᶠ i in l, ∀ᵐ x : ℝ, ‖F i x‖ ≤ B x := by
    filter_upwards [hn.eventually hc] with i hi
    have h₀ : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff];simp
    filter_upwards [h₀] with x hx
    have hA := ceiling_pos hf.centred hf.unit γ (NeZero.pos (n i))
    have hv := div_nonneg (vacuumMode_nonneg (S i) f k (site (n i) x).natAbs) hA.le
    simp only [F,G,norm_mul,Real.norm_of_nonneg hv]
    exact (mul_le_of_le_one_left hv (abs_cos_le_one _)).trans (hi _ (ho i) k x hx)
  rw [← spatialPair_integral]
  have he := tendsto_integral_filter_of_dominated_convergence (F := F) B
    (.of_forall hm) hd hb (f := spatialPair κ (W 0 (origin,⟨2,0,0⟩)) k)
  have h₀ : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff];simp
  refine (he (h₀.mono fun x hx => h.site_limit hw hf hn ho hp k hx)).congr' ?_
  filter_upwards [hd] with i hi
  have hn' : (0:ℝ) < n i := by exact_mod_cast NeZero.pos _
  refine (integral_sites (F := G i) hn' (hb.mono' (hm i) hi)).trans ?_
  simp only [G,RCLike.ofReal_real_eq_id,id_eq,vacuumSample,← mul_div_assoc,tsum_div_const]
  ring

/-- Only the countable family of matrix-element limits, the growing
circumference and the scaled momentum enter dominated convergence. -/
theorem HasTable.sample_limit
    (h : HasTable l S f (fun i => ceiling f γ (n i)) (W 0))
    (hw : Control W (ζ+γ)) (hf : Reference f γ ζ) (hu : ζ+γ < 2)
    (hn : Tendsto n l atTop) (ho : ∀ i, (S i).Orthonormal)
    (hp : Tendsto (fun i => p i * n i) l (𝓝 (2*π*κ))) (k : ℤ) :
    Tendsto (fun i => vacuumSample (S i) f k (p i) / ceiling f γ (n i)) l
      (𝓝 (W 0 (origin,⟨2,0,0⟩) / (2*π)^2 *
        Thermal.sample (Thermal.cylinder (2/15)) κ k.natAbs)) := by
  let T := fun i => table (S i) f (ceiling f γ (n i))
  let L := comap n atTop ⊓ comap (fun i => p i * n i) (𝓝 (2*π*κ)) ⊓ comap T (𝓝 (W 0))
  have ht : Tendsto T l (𝓝 (W 0)) := tendsto_pi_nhds.mpr h
  have hl : l ≤ L := le_inf (le_inf (tendsto_iff_comap.mp hn) (tendsto_iff_comap.mp hp))
    (tendsto_iff_comap.mp ht)
  have ht' : Tendsto T L (𝓝 (W 0)) := tendsto_iff_comap.mpr inf_le_right
  have h' : HasTable L S f (fun i => ceiling f γ (n i)) (W 0) := tendsto_pi_nhds.mp ht'
  have hn' : Tendsto n L atTop := tendsto_iff_comap.mpr (inf_le_left.trans inf_le_left)
  have hp' : Tendsto (fun i => p i * n i) L (𝓝 (2*π*κ)) :=
    tendsto_iff_comap.mpr (inf_le_left.trans inf_le_right)
  exact (h'.sample_integral hw hf hu hn' ho hp' k).mono_left hl

end Quench.Potts.Three.Magnetic
