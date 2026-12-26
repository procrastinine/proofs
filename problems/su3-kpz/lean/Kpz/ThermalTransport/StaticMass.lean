import Kpz.ThermalState.FieldCoercive
import Kpz.ThermalTransport.Bond
import Kpz.ThermalTransport.Volume
import Kpz.ThermalTransport.Realization

/-!
# Uniform lower bound on the static structure factor

Coercivity of finite Gibbs covariances passes first to each fixed finite
linear combination of translates and then to the Fourier limit. The
bound holds at every momentum for every nonzero traceless single-site
observable, with no symmetry or conservation condition on the interaction.
-/

noncomputable section

open Matrix Filter Kpz.Setting Kpz.Yangian Kpz.Lax Kpz.ThermalState
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

/-- Placement into the box, as a linear map before taking expectations. -/
def boxMap (n : ℕ) (x : ℤ) : Loc d →ₗ[ℂ] Matrix (box d n) (box d n) ℂ where
  toFun := inBox n x
  map_add' _ _ := toMat_add _ _ _
  map_smul' _ _ := toMat_smul _ _ _

private theorem localized_spin (q : One d) (N : ℕ) (f : ℕ → ℂ) (n : ℕ) (hn : N ≤ n) :
    ∃ (s : Finset (Fin (edges n+1))) (g : Fin (edges n+1) → ℂ),
      inBox n 0 (∑ j ∈ Finset.range N, f j • translate j (spinDensity q)) = weightedSpin s q g ∧
      amplitudeSq s g = ∑ j ∈ Finset.range N, ‖f j‖^2 := by
  choose i hi he using fun j : Fin N => inBox_spin_at q j n (by omega)
  have hinj : Function.Injective i := by
    intro j j' h
    have ht := hi j
    rw [h,hi] at ht
    omega
  let g (p : Fin (edges n+1)) := f (offset (middle n).castSucc p).toNat
  have hg (j : Fin N) : g (i j) = f j := by simp [g,hi]
  refine ⟨Finset.univ.image i,g,?_,?_⟩
  · change boxMap n 0 _ = _
    rw [weightedSpin,Finset.sum_image hinj.injOn,← Fin.sum_univ_eq_sum_range
      (fun j => f j • translate j (spinDensity q)) N,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,hg]
    exact congrArg (fun W => f j • W) (he j)
  · rw [amplitudeSq,Finset.sum_image hinj.injOn,
      ← Fin.sum_univ_eq_sum_range (fun j => ‖f j‖^2) N]
    simp only [hg]

namespace GibbsLimit

variable {f : One d} (G : GibbsLimit η β f) (q : One d)

/-- Coercivity for arbitrary finite coefficient sequences in the physical space. -/
theorem spin_coercive (hq : trace q = 0) (hne : q ≠ 0) (g : ℕ → ℂ) (N : ℕ) :
    fieldCoercivity η β q f * ∑ j ∈ Finset.range N, ‖g j‖^2 ≤
      ‖∑ j ∈ Finset.range N, g j • G.form.T j (G.form.embed (spinDensity q))‖^2 := by
  let v := ∑ j ∈ Finset.range N, g j • translate j (spinDensity q)
  have he : G.form.embed v =
      ∑ j ∈ Finset.range N, g j • G.form.T j (G.form.embed (spinDensity q)) := by
    simp only [v,map_sum,map_smul,G.form.T_embed]
  rw [← he]
  have ht := (Complex.continuous_re.tendsto _).comp (G.limit v v 0)
  rw [← G.inner_embed,inner_self_eq_norm_sq_to_K] at ht
  have hlim : Tendsto (fun n => (covariance (fieldEnergy η β f (edges n)) (inBox n 0 v) (inBox n 0 v) 1).re)
      atTop (𝓝 (‖G.form.embed v‖^2)) := by
    simpa only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] using ht
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨s,a,hv,ha⟩ := localized_spin q N g n hn
  rw [centered_pair _ _ _ _ (G.field_herm _),← ha,show inBox n 0 v = _ from hv]
  exact field_coercive η β q G.conserved G.real s a hq hne

/-- The lower bound is independent of momentum. -/
theorem spin_mass_lower (hq : trace q = 0) (hne : q ≠ 0) (k : ℝ) :
    fieldCoercivity η β q f ≤ ‖(G.momentum k).embed (spinDensity q)‖^2 := by
  let u := G.form.embed (spinDensity q)
  have h := G.equilibrium.wave_limit (G.embed_local (spinDensity q))
    (G.embed_local (spinDensity q)) k 0
  rw [← G.momentum_inner] at h
  have ht : Tendsto (fun N : ℕ => ‖G.equilibrium.wave u k N‖^2 / (N:ℝ)) atTop
      (𝓝 (‖(G.momentum k).embed (spinDensity q)‖^2)) := by
    simpa [u,G.equilibrium.time_zero,inner_self_eq_norm_sq_to_K,Function.comp_def] using h.norm
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (by positivity)]
  simpa only [norm_ph,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using!
    G.spin_coercive q hq hne (fun j => ph k j) N

theorem susceptibility_eq_zero_mode :
    G.susceptibility q = ‖(G.momentum 0).embed (spinDensity q)‖^2 := by
  have h := G.momentum_inner 0 (spinDensity q) (spinDensity q)
  rw [← G.pairing_eq,inner_self_eq_norm_sq_to_K] at h
  have hs := G.pairing_summable 0 (spinDensity q) (spinDensity q)
  have hr := congrArg Complex.re h.symm
  unfold pairing at hr
  rw [Complex.re_tsum hs] at hr
  simp [ph,susceptibility] at hr ⊢
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at hr
  exact hr

/-- Strict positivity of the susceptibility, even for a bond without
a Lie symmetry. -/
theorem susceptibility_positive (hq : trace q = 0) (hne : q ≠ 0) :
    0 < G.susceptibility q := by
  rw [G.susceptibility_eq_zero_mode]
  exact (fieldCoercivity_pos η β q f hne).trans_le (G.spin_mass_lower q hq hne 0)

end GibbsLimit
end Kpz.ThermalTransport
