import Kpz.ThermalOrder.LinearMass
import Kpz.ThermalOrder.EndResponse

/-!
# Charges that a nonzero mean makes diffusive at most

A state with a commuting field can have nonzero means of the conserved charges. For a conserved ordered sum of two charges the means select a combination of the charges. The second moment of this
combination grows at most linearly in time.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Setting Kpz.LaxFamily Kpz.Lax Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d w w' m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ q : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z : Obs d w} {U : Obs d w'}

theorem NearDerivative.add (hψ : Admissible η ψ) {q' : One d} (h : NearDerivative η β ψ q) (h' : NearDerivative η β ψ q') : NearDerivative η β ψ (q+q') := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨B',hB',h'⟩ := h'
  refine ⟨B+B',by positivity,fun k => ?_⟩
  filter_upwards [h k,h' k] with R h h' n F hn hF
  have hH := hψ.exponent β n
  obtain ⟨W,a₁,a₂⟩ := h n F hn hF
  obtain ⟨V,b₁,b₂⟩ := h' n F hn hF
  refine ⟨W+V,?_,?_⟩
  · simp only [jcur2_add,placeAt_add,smul_add,sum_add_distrib,map_add]
    rw [add_sub_add_comm]
    exact (deviation_sum _ _ _ _ hH).trans ((add_le_add a₁ b₁).trans_eq (by ring))
  · exact (deviation_sum _ _ _ _ hH).trans ((add_le_add a₂ b₂).trans_eq (by ring))

theorem NearDerivative.smul (hψ : Admissible η ψ) (h : NearDerivative η β ψ q) (z : ℂ) : NearDerivative η β ψ (z•q) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨(‖z‖+1)*B,by positivity,fun k => ?_⟩
  filter_upwards [h k] with R h n F hn hF
  have hH := hψ.exponent β n
  obtain ⟨W,a₁,a₂⟩ := h n F hn hF
  have key {y e : ℝ} (hy : y ≤ B*e) (he : 0 ≤ e) : ‖z‖*y ≤ (‖z‖+1)*B*e := by
    calc _ ≤ ‖z‖*(B*e) := mul_le_mul_of_nonneg_left hy (norm_nonneg z)
      _ ≤ (‖z‖+1)*(B*e) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  refine ⟨z•W,?_,?_⟩
  · have e : ∑ x ∈ box n, F x•placeAt (η.jcur2 (z•q)) n x = z•∑ x ∈ box n, F x•placeAt (η.jcur2 q) n x := by
      rw [smul_sum]
      exact sum_congr rfl fun x _ => by rw [jcur2_smul,placeAt_smul,smul_comm]
    rw [e,map_smul,← smul_sub,dev_smul hH]
    exact key a₁ (by positivity)
  · rw [dev_smul hH]
    exact key a₂ (by positivity)

/-- The spin function of a charge whose mean tends to zero in the bulk. -/
theorem spin_limit (hψ : Admissible η ψ) (hc : η.Conserves q) (hq : qᴴ = q) (ht : trace q = 0) (hn : q ≠ 0) (hz : bulkMean η β ψ q = 0) (t : ℝ) (x : ℤ) :
    Tendsto (polarSpin η β ψ q t x) atTop (𝓝 ((polarCharge η β hψ.conserved hψ.herm q hc ht hn).correlation.C t x)) := by
  let G := hψ.limit β
  have h₁ := G.correlation_limit q hc (G.susceptibility_positive _ ht hn) t x
  let Y (n : ℕ) := evo (chainH η n) t (inBox n 0 (translate x (spinDensity q)))
  let μ (n : ℕ) := gibbs (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q)
  have h₂ : Tendsto (fun n => μ n*gibbs (fieldEnergy η β ψ (edges n)) 1 (Y n)) atTop (𝓝 0) := by
    have k₁ : Tendsto (fun n => ‖μ n‖*‖q‖) atTop (𝓝 0) := by
      have := (tendsto_bulkMean (β:=β) hψ q).norm.mul_const ‖q‖
      rwa [hz,norm_zero,zero_mul] at this
    refine squeeze_zero_norm' ?_ k₁
    filter_upwards [eventually_ge_atTop x.natAbs] with n hx
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_gibbs_le _ _ _ (hψ.exponent β _)).trans ?_) (norm_nonneg _)
    obtain ⟨j,-,e⟩ := inBox_spin_at q x n hx
    simp only [Y]
    rw [opnorm_evo (H:=chainH η n) (η.HZ_conjTranspose 0 _),e]
    exact Kpz.Experiment.norm_loc_op_le _ q
  have h₃ := h₁.add ((Complex.continuous_re.tendsto _).comp h₂)
  rw [Complex.zero_re,add_zero] at h₃
  refine h₃.congr fun n => ?_
  rw [Function.comp_apply,← Complex.add_re,fieldPair,covariance,connected,inBox_spin,conjTranspose_loc,hq]
  change (gibbs _ 1 (_*Y n)-μ n*gibbs _ 1 (Y n)+μ n*gibbs _ 1 (Y n)).re = _
  rw [sub_add_cancel]
  rfl

/-- The conclusion that a conserved charge spreads at most diffusively in the state with the field `ψ`. The spin function in the first line is the limit of the open chains. The weight of the current of the charge
in the frequencies up to `v` is at most of the order of `v` plus the wave number, the response of the current is bounded, and the second moment grows at most linearly in time. -/
def AtMostDiffusive (η : Bond d) (β : ℝ) (ψ q : One d) : Prop :=
  ∃ (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0), let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
    (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (A.correlation.C t x))) ∧ ∃ C : ℝ, (∀ k v : ℝ, 0 < v → v ≤ 1 → A.spectrum.symm.currentMass k v ≤ C*(v+Dk k)) ∧
    (∀ T : ℝ, 1 ≤ T → A.spectrum.symm.diffusivity T ≤ C) ∧ ∀ t : ℝ, polarMoment η β ψ q 2 t ≤ C*(1+|t|)

/-- A charge spreads at most diffusively if its weighted currents are nearly time derivatives. -/
theorem NearDerivative.diffusive (h : NearDerivative η β ψ q) (hψ : Admissible η ψ) (hc : η.Conserves q) (hq : qᴴ = q) (ht : trace q = 0) (hn : q ≠ 0) (hz : bulkMean η β ψ q = 0) : AtMostDiffusive η β ψ q := by
  let G := hψ.limit β
  let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
  have hs := spin_limit (β:=β) hψ hc hq ht hn hz
  obtain ⟨C,hC,h₁⟩ := h.mass G hc (G.susceptibility_positive _ ht hn) hq
  have hD : Dk 0 = 0 := by simp [Dk]
  obtain ⟨K,hK,h₂⟩ := response_bounded A.spectrum.symm hC fun v hv hv₁ => by
    have := h₁ 0 v hv hv₁
    rwa [hD,add_zero] at this
  have hDk (k : ℝ) : 0 ≤ Dk k := by unfold Dk; positivity
  refine ⟨hψ,hc,ht,hn,hs,C+8*K,fun k v hv hv₁ => (h₁ k v hv hv₁).trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hv.le (hDk k))),fun T hT => (h₂ T hT).trans (by linarith),fun t => ?_⟩
  rw [moment_variance hψ hc ht hn hs]
  exact (variance_linear _ h₂ t).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- The mean of the mean charge vanishes in the bulk since the coefficients are skew. -/
theorem meanCharge_mean (hψ : Admissible η ψ) (hc : ∀ p, c p.swap = -c p) : bulkMean η β ψ (meanCharge η β ψ D c) = 0 := by
  let μ (i : ι) := bulkMean η β ψ (D i)
  have h₁ : Tendsto (fun n : ℕ => gibbs (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc (meanCharge η β ψ D c))) atTop (𝓝 (∑ p : ι × ι, ((c p:ℂ)*μ p.2)*μ p.1)) := by
    simp only [meanCharge,Kpz.Lax.loc_sum,Kpz.Lax.loc_smul,gibbs_sum,gibbs_smul]
    exact tendsto_finsetSum _ fun p _ => (tendsto_bulkMean hψ _).const_mul _
  rw [tendsto_nhds_unique (tendsto_bulkMean hψ _) h₁]
  have h₂ : ∑ p : ι × ι, ((c p:ℂ)*μ p.2)*μ p.1 = -∑ p : ι × ι, ((c p:ℂ)*μ p.2)*μ p.1 := by
    rw [← sum_neg_distrib,← (Equiv.prodComm ι ι).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    change ((c p.swap:ℂ)*μ p.1)*μ p.2 = _
    rw [hc p,Complex.ofReal_neg]
    ring
  exact self_eq_neg.mp h₂

theorem meanCharge_conserves (hc : ∀ i, η.Conserves (D i)) : η.Conserves (meanCharge η β ψ D c) := by
  have h₁ (i : Fin 2) : loc i (meanCharge η β ψ D c) = ∑ p : ι × ι, ((c p:ℂ)*bulkMean η β ψ (D p.2))•loc i (D p.1) := by
    simp only [meanCharge,Kpz.Lax.loc_sum,Kpz.Lax.loc_smul]
  rw [Bond.Conserves,h₁,h₁,← sum_add_distrib,mul_sum,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [← smul_add,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg _ (hc p.1)

theorem meanCharge_herm (hψ : Admissible η ψ) (hD : ∀ i, (D i)ᴴ = D i) : (meanCharge η β ψ D c)ᴴ = meanCharge η β ψ D c := by
  rw [meanCharge,conjTranspose_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul,hD,← bulkMean_real (β:=β) hψ (hD p.2),← Complex.ofReal_mul,RCLike.star_def,Complex.conj_ofReal]

/-- **A linear upper bound for the charge selected by the means.** It suffices that one ordered sum of two charges is conserved after a local correction. The charges need not have mean zero. -/
theorem EndConserved.mean_diffusive {L R : Obs d w} {Z : Obs d w} (he : EndConserved η D c Z L R m) (hψ : Admissible η ψ) (hD : ∀ i, (D i)ᴴ = D i) (hc : ∀ i, η.Conserves (D i))
    (ht : trace (meanCharge η β ψ D c) = 0) (hn : meanCharge η β ψ D c ≠ 0) : AtMostDiffusive η β ψ (meanCharge η β ψ D c) := by
  have h := he.local_form hc
  exact (h.near_derivative hψ hc).diffusive hψ (meanCharge_conserves hc) (meanCharge_herm hψ hD) ht hn (meanCharge_mean hψ h.skew)

end Kpz.ThermalOrder
