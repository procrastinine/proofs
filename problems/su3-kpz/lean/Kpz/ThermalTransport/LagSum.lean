import Kpz.ThermalTransport.LagBound

/-!
# Reduction of a Fourier test to finitely many translated bonds

The error after truncating the exact sum is controlled by the norm
of the modulated test and a constant independent of the packet,
representation and number of sweeps.
-/

noncomputable section
open Filter Real Kpz.Setting
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

private theorem finite_approximation {f : ℤ → ℂ} {g : ℤ → ℝ} {I : Finset ℤ}
    (hs : Summable g) (hg : ∀ m, 0 ≤ g m) (h : ∀ m ∉ I, ‖f m‖ ≤ g m) :
    Summable f ∧ ‖∑' m, f m - ∑ m ∈ I, f m‖ ≤ ∑' m, g m := by
  let F (m : ℤ) := if m ∈ I then f m else 0
  have hF : Summable F := summable_of_ne_finset_zero (s := I) fun m hm => ite_eq_right hm
  have he : ∑' m, F m = ∑ m ∈ I, f m := by
    rw [tsum_eq_sum (s := I) (fun m hm => show F m = 0 from ite_eq_right hm)]
    exact Finset.sum_congr rfl fun m hm => ite_eq_left hm
  have ht : ∀ m, ‖f m - F m‖ ≤ g m := by
    intro m
    by_cases hm : m ∈ I
    · simpa [F,hm] using hg m
    · simpa [F,hm] using h m hm
  have hd := hs.of_norm_bounded ht
  have hf : Summable f := by simpa using hd.add hF
  refine ⟨hf,?_⟩
  rw [← he,← hf.tsum_sub hF]
  exact (norm_tsum_le_tsum_norm hd.norm).trans (hd.norm.tsum_le_tsum ht hs)

def lagInterval (H : ℕ) : Finset ℤ := Finset.Icc (-(H:ℤ)) H

namespace GibbsLimit

variable {d P U B R : ℕ} [NeZero d] {η : Bond d} {β M K : ℝ}
    {G : GibbsLimit η β} {y : G.form.H} {v : Loc d}

/-- The exact swept operator is used at each retained lag. -/
def restrictedWindow (G : GibbsLimit η β) (v : Loc d) (y : G.form.H)
    (k : ℝ) (R H : ℕ) : ℂ :=
  (R:ℂ)⁻¹ * ∑ m ∈ lagInterval H,
    ph k m * ⟪G.equilibrium.wave (G.form.embed v) k R,G.form.T m y⟫_ℂ

def lagConstant (G : GibbsLimit η β) (M : ℝ) := ∑' m : ℤ, G.lagMajorant M m

theorem lagConstant_nonneg (G : GibbsLimit η β) (hM : 0 ≤ M) :
    0 ≤ G.lagConstant M := tsum_nonneg (G.lagMajorant_nonneg hM)

theorem Localized.window (h : G.Localized K P U B M y)
    (hM : 0 ≤ M) (hU : 1 ≤ U) (hg : G.margin ≤ U)
    (hl : ∀ V ≥ U, (3+bufferLength K P 11 V)^2 ≤ V)
    (hv : Supported v R) (hr : R ≤ U^2) (hb : B ≤ U^3) (k : ℝ) :
    Summable (fun m => ⟪G.equilibrium.wave (G.form.embed v) k R,G.form.T m y⟫_ℂ) ∧
    ‖G.equilibrium.window (G.form.embed v) y k R‖ ≤
      ‖G.restrictedWindow v y k R (G.cutoff K P U (2*R) B)‖ +
        (R:ℝ)⁻¹ * (‖G.equilibrium.wave (G.form.embed v) k R‖ *
          ((U:ℝ)^8)⁻¹ * G.lagConstant M) := by
  let w := G.equilibrium.wave (G.form.embed v) k R
  let f (m : ℤ) := ph k m * ⟪w, G.form.T m y⟫_ℂ
  let I := lagInterval (G.cutoff K P U (2*R) B)
  have hs := (G.lagMajorant_summable M).mul_left (‖w‖ * ((U:ℝ)^8)⁻¹)
  have hw := testWave_supported hv k R
  rw [← two_mul] at hw
  have h₁ : ∀ m ∉ I, ‖f m‖ ≤ ‖w‖ * ((U:ℝ)^8)⁻¹ * G.lagMajorant M m := by
    intro m hm
    simp only [I,lagInterval,Finset.mem_Icc] at hm
    have hd := h.lag hU hg hl hw (by gcongr) hb m (by omega)
    rw [G.testWave_embed] at hd
    simpa only [f,w,norm_mul,norm_ph,one_mul] using hd
  obtain ⟨hf,he⟩ := finite_approximation hs
    (fun m => mul_nonneg (by positivity) (G.lagMajorant_nonneg hM m)) h₁
  refine ⟨Summable.of_norm (by simpa only [f,w,norm_mul,norm_ph,one_mul] using hf.norm),?_⟩
  rw [tsum_mul_left] at he
  change ‖(R:ℂ)⁻¹ * ∑' m, f m‖ ≤ ‖(R:ℂ)⁻¹ * ∑ m ∈ I, f m‖ + _
  apply le_trans (norm_le_norm_sub_add _ ((R:ℂ)⁻¹ * ∑ m ∈ I, f m))
  rw [← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,add_comm]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity)) _

end GibbsLimit
end Kpz.ThermalTransport
