import Kpz.ThermalCorrected.BondGrowth
import Mathlib.Analysis.Complex.Schwarz

/-!
# Relative Gibbs weights depend smoothly on the energy near a cut

The relative weight of two energies is an analytic function of the local
term. Since it is bounded in a fixed ball, a small change of this term
changes the weight by a comparable amount, by the Schwarz lemma. As an
application, the commutator of a relative weight with a matrix on the
registers is bounded by the commutator of the local term.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalState.Amplification
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected

variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [NeZero d]

theorem weight_differentiable (H D : Joint α d (n+1)) (t : ℝ) :
    Differentiable ℂ fun z : ℂ => ThermalState.weight (H+z•D) t := by
  have h₁ : Differentiable ℂ (NormedSpace.exp : Joint α d (n+1) → Joint α d (n+1)) := fun x =>
    (NormedSpace.exp_analytic (𝕂:=ℂ) x).differentiableAt
  refine h₁.comp (?_ : Differentiable ℂ fun z : ℂ => t•(-(H+z•D)))
  exact ((differentiable_const H).add (differentiable_id.smul_const D)).neg.const_smul t

/-- A small change of the local term changes the relative weight by a comparable amount. -/
theorem ratio_change (η : Bond d) (t B : ℝ) (r M : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))},
      Growth U A M → (U 0).card ≤ r → ∀ (X X' Y : Joint α d (n+1)), OnSites A X → OnSites A X' → OnSites A Y →
        ‖X‖ ≤ B → ‖X'‖ ≤ B → ‖Y‖ ≤ B → ∀ (S S' : Finset (Fin n)) (s : ℝ), |s| ≤ |t| → ∀ k : ℕ,
          ‖imaginary (siteHom α _ (bondEnergy η S')) s (layerRatio η S U t X' Y k-layerRatio η S U t X Y k)‖ ≤ C*‖X'-X‖ := by
  obtain ⟨C,hC,h⟩ := ratio_local η t (B+1) r M (q:=2) (by norm_num)
  refine ⟨4*C,by positivity,fun {n α} _ _ _ {U A} hU hr X X' Y hX hX' hY hx hx' hy S S' s hs k => ?_⟩
  let f (z : ℂ) : Joint α d (n+1) := imaginary (siteHom α _ (bondEnergy η S')) s (layerRatio η S U t (X+z•(X'-X)) Y k)
  have hf₀ : f 0 = imaginary (siteHom α _ (bondEnergy η S')) s (layerRatio η S U t X Y k) := by
    simp only [f,zero_smul,add_zero]
  have hf₁ : f 1 = imaginary (siteHom α _ (bondEnergy η S')) s (layerRatio η S U t X' Y k) := by
    simp only [f,one_smul,add_sub_cancel]
  have hsub : imaginary (siteHom α _ (bondEnergy η S')) s (layerRatio η S U t X' Y k-layerRatio η S U t X Y k) = f 1-f 0 := by
    rw [hf₀,hf₁]
    simp only [imaginary,Matrix.mul_sub,Matrix.sub_mul]
  rw [hsub]
  have hbound (z : ℂ) (hz : ‖z‖*‖X'-X‖ ≤ 1) : ‖f z‖ ≤ C := by
    refine (h hU hr (X+z•(X'-X)) Y (hX.add ((hX'.sub hX).smul z)) hY ?_ (by linarith) S S' s hs k).1
    refine (norm_add_le _ _).trans (add_le_add hx ?_)
    rwa [norm_smul]
  have h₀ : ‖f 0‖ ≤ C := hbound 0 (by simp)
  by_cases hΔ : 1/2 ≤ ‖X'-X‖
  · have h₁ : ‖f 1‖ ≤ C := by
      rw [hf₁]
      exact (h hU hr X' Y hX' hY (by linarith) (by linarith) S S' s hs k).1
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  · push Not at hΔ
    rcases eq_or_ne X' X with rfl | hne
    · rw [hf₀,hf₁]
      simp
    have hρ : 0 < ‖X'-X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hd : Differentiable ℂ f := by
      have h₁ : Differentiable ℂ fun z : ℂ => ThermalState.weight (layerEnergy η S U X k+z•(X'-X)) t :=
        weight_differentiable _ _ _
      have h₂ (z : ℂ) : layerEnergy η S U (X+z•(X'-X)) k = layerEnergy η S U X k+z•(X'-X) := (add_assoc _ _ _).symm
      simp only [f,imaginary,layerRatio,h₂]
      exact ((h₁.mul_const _).const_mul _).mul_const _
    have hm : Set.MapsTo f (Metric.ball 0 (1/‖X'-X‖)) (Metric.closedBall (f 0) (2*C)) := by
      intro z hz
      rw [mem_ball_zero_iff,lt_div_iff₀ hρ] at hz
      rw [mem_closedBall_iff_norm]
      refine (norm_sub_le _ _).trans ?_
      linarith [hbound z hz.le]
    have h₁ : (1:ℂ) ∈ Metric.ball (0:ℂ) (1/‖X'-X‖) := by
      rw [mem_ball_zero_iff,norm_one,lt_div_iff₀ hρ]
      linarith
    have h₂ := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hm h₁
    rw [dist_eq_norm,dist_zero_right,norm_one,mul_one,div_div_eq_mul_div,div_one] at h₂
    refine h₂.trans ?_
    nlinarith

/-- Evolution in imaginary time as an algebra homomorphism. -/
def evolve {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix ι ι ℂ where
  toFun := imaginary H t
  map_one' := by simp only [imaginary,Matrix.mul_one,weight_neg_mul]
  map_mul' X Y := imaginary_mul H t X Y
  map_zero' := by simp only [imaginary,Matrix.mul_zero,Matrix.zero_mul]
  map_add' X Y := by simp only [imaginary,Matrix.mul_add,Matrix.add_mul]
  commutes' c := by
    simp only [imaginary,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,weight_neg_mul]

theorem evolve_apply {ι : Type} [Fintype ι] [DecidableEq ι] (H X : Matrix ι ι ℂ) (t : ℝ) : evolve H t X = imaginary H t X := rfl

theorem evolve_swap {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Matrix ι ι ℂ} (h : Commute H K) (X : Matrix ι ι ℂ)
    (s t : ℝ) : imaginary H s (imaginary K t X) = imaginary K t (imaginary H s X) := by
  have hc (v w : ℝ) : ThermalState.weight H v*ThermalState.weight K w = ThermalState.weight K w*ThermalState.weight H v :=
    (commute_weight H v (commute_weight K w h.symm).symm).eq
  simp only [imaginary]
  calc _ = (ThermalState.weight H (-s)*ThermalState.weight K (-t))*X*(ThermalState.weight K t*ThermalState.weight H s) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hc,← hc s t]
        simp only [Matrix.mul_assoc]

theorem evolve_derivative {ι : Type} [Fintype ι] [DecidableEq ι] (H X : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℝ => imaginary H t X) (H*X-X*H) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => ThermalState.weight H t) (ThermalState.weight H 0*(-H)) 0 := hasDerivAt_weight H 0
  have h₀ : HasDerivAt (ThermalState.weight H) (ThermalState.weight H 0*(-H)) (-(0:ℝ)) := by
    rw [neg_zero]
    exact hasDerivAt_weight H 0
  have h₂ : HasDerivAt (fun t : ℝ => ThermalState.weight H (-t)) ((-1 : ℝ)•(ThermalState.weight H 0*(-H))) 0 :=
    h₀.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have h₃ := (h₂.mul_const X).mul h₁
  refine h₃.congr_deriv ?_
  simp only [neg_zero,ThermalState.weight_zero,Matrix.one_mul,neg_smul,one_smul,neg_neg,Matrix.mul_neg,Matrix.mul_one]
  exact (sub_eq_add_neg _ _).symm

/-- A bound for small evolutions gives a bound for commutators. -/
theorem commutator_limit {ι : Type} [Fintype ι] [DecidableEq ι] {H X Y : Matrix ι ι ℂ} {C : ℝ}
    (h : ∀ᶠ u : ℝ in nhds 0, ‖imaginary H u Y-Y‖ ≤ C*‖imaginary H u X-X‖) : ‖⁅H,Y⁆‖ ≤ C*‖⁅H,X⁆‖ := by
  have hs₀ (Z : Matrix ι ι ℂ) : imaginary H 0 Z = Z := by
    simp only [imaginary,neg_zero,ThermalState.weight_zero,Matrix.one_mul,Matrix.mul_one]
  have hd₁ := (evolve_derivative H X).tendsto_slope_zero
  have hd₂ := (evolve_derivative H Y).tendsto_slope_zero
  refine le_of_tendsto_of_tendsto hd₂.norm (hd₁.norm.const_mul C) ((h.filter_mono nhdsWithin_le_nhds).mono fun u hu => ?_)
  beta_reduce
  rw [zero_add,hs₀,hs₀,norm_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

/-- The commutator of a relative weight with a matrix on the registers. -/
theorem ratio_commutator (η : Bond d) (t B : ℝ) (r M : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))},
      Growth U A M → (U 0).card ≤ r → ∀ (X Y : Joint α d (n+1)), OnSites A X → OnSites A Y → ‖X‖ ≤ B → ‖Y‖ ≤ B →
        ∀ F : Matrix α α ℂ, Commute (auxHom α (Cfg d (n+1)) F) Y → ∀ (S S' : Finset (Fin n)) (s : ℝ), |s| ≤ |t| → ∀ k : ℕ,
          ‖imaginary (siteHom α _ (bondEnergy η S')) s ⁅auxHom α (Cfg d (n+1)) F,layerRatio η S U t X Y k⁆‖ ≤
            C*‖⁅auxHom α (Cfg d (n+1)) F,X⁆‖ := by
  obtain ⟨C,hC,h⟩ := ratio_change η t (B+1) r M
  refine ⟨C,hC,fun {n α} _ _ _ {U A} hU hr X Y hX hY hx hy F hF S S' s hs k => ?_⟩
  let Φ := auxHom α (Cfg d (n+1)) F
  have hs₁ (T : Finset (Fin n)) (u : ℝ) : imaginary Φ u (siteHom α _ (bondEnergy η T)) = siteHom α _ (bondEnergy η T) :=
    imaginary_of_commute _ _ _ (aux_site_comm _ _)
  have hr₁ (u : ℝ) : imaginary Φ u (layerRatio η S U t X Y k) = layerRatio η S U t (imaginary Φ u X) Y k := by
    change evolve Φ u _ = _
    rw [layerRatio,map_mul,← weight_hom,← weight_hom,layerEnergy,layerEnergy,map_add,map_add,evolve_apply,evolve_apply,
      evolve_apply,hs₁,imaginary_of_commute _ _ _ hF]
    rfl
  have hX₁ (u : ℝ) : OnSites A (imaginary Φ u X) := by
    have hw (v : ℝ) : OnSites A (ThermalState.weight Φ v) := fun j hj a b => (commute_weight _ _ (OnSites.aux F j hj a b)).eq
    exact ((hw _).mul hX).mul (hw _)
  let E := imaginary (siteHom α _ (bondEnergy η S')) s
  have hc : ∀ᶠ u : ℝ in nhds 0, ‖imaginary Φ u X‖ ≤ B+1 := by
    have h₁ : Filter.Tendsto (fun u : ℝ => ‖imaginary Φ u X‖) (nhds 0) (nhds ‖imaginary Φ 0 X‖) :=
      (evolve_derivative Φ X).continuousAt.norm
    refine h₁.eventually_le_const ?_
    simp only [imaginary,neg_zero,ThermalState.weight_zero,Matrix.one_mul,Matrix.mul_one]
    linarith
  have he : E ⁅Φ,layerRatio η S U t X Y k⁆ = ⁅Φ,E (layerRatio η S U t X Y k)⁆ := by
    change evolve _ s ⁅Φ,_⁆ = ⁅Φ,evolve _ s _⁆
    rw [Ring.lie_def,map_sub,map_mul,map_mul,evolve_apply _ Φ,imaginary_of_commute _ _ _ (aux_site_comm F _).symm,Ring.lie_def]
  change ‖E ⁅Φ,_⁆‖ ≤ C*‖⁅Φ,X⁆‖
  rw [he]
  refine commutator_limit (hc.mono fun u hu => ?_)
  have h₁ := h hU hr X (imaginary Φ u X) Y hX (hX₁ u) hY (by linarith) hu (by linarith) S S' s hs k
  refine le_trans (le_of_eq ?_) h₁
  rw [← hr₁]
  change ‖imaginary Φ u (imaginary _ s _)-evolve _ s _‖ = ‖evolve _ s (_-_)‖
  rw [map_sub,evolve_swap (aux_site_comm F _)]
  rfl

end Kpz.ThermalCorrected
