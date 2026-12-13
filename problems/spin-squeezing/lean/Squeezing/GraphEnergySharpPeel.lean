module

public import Squeezing.GraphEnergySharpAffine

@[expose] public section

/-!
# Measuring one axis in a family of variational estimates

The integer measurement record supplies the trial centers. Each outcome
pays its Gaussian weight by the cap on that particular affine test. No
positivity assumption on individual outcome probabilities is needed.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι] {A : Single} {G H K σ : Op N}
  {v : ι → Fin N → ℝ} {k : ι → ℝ} {L D C E M q : ℝ}

/-- Earlier centers are fixed, while their total loss may double. -/
def Prior (H : Op N) (C : ℝ) : Prop :=
  ∀ ⦃κ : Type⦄ [Fintype κ] ⦃P : κ → Op N⦄ ⦃u : Fin N → ℝ⦄,
    Localized P u → ∀ σ : Op N, Density σ →
    mean σ (channel P H) ≤ 2*mean σ H + C*∑ j, u j ^ 2

theorem Prior.zero (N : ℕ) : Prior (0:Op N) 0 := by
  intro κ _ P u _ σ _
  have hz : channel P 0 = 0 := by simp [channel,compress]
  rw [hz,mean_zero]
  simp

theorem Prior.add (h : Prior H C) (k : Prior K E) : Prior (H+K) (C+E) := by
  intro κ _ P u hp σ d
  rw [channel_add,mean_add,mean_add]
  linarith only [h hp σ d,k hp σ d]

theorem Frame.prior (hv : Frame v L) (hl : 0 ≤ L) (ha : Axis A) (t : ι → ℝ) :
    Prior (losses A v t) (8*L) := by
  intro κ _ P u hp σ d
  exact hv.loss hl hp ha d t

theorem peel (hv : Frame v L) (hn : 0 < N) (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (ha : Axis A) (hd : 0 ≤ D) (hg : G.toLinearMap.IsSymmetric) (hc : Cost G M)
    (hh : H.toLinearMap.IsSymmetric) (hp : Prior H C)
    (ht : ∀ a : ι → ℝ, Capped (G - (D:ℂ) • H - (D:ℂ) • losses A v a)
      (q - debit (precision N k) a)) :
    Capped (G - ((2*D:ℝ):ℂ) • H)
      (q + (M + D*(C+1))*Fintype.card ι + recordPrice (precision N k)) := by
  classical
  obtain ⟨p⟩ := panel_exists N ha
  let t (n : p.Record v) (i : ι) := ((n i).val:ℝ)
  let T (n : p.Record v) := G - (D:ℂ) • H - (D:ℂ) • losses A v (t n)
  have hs (n : p.Record v) : (T n).toLinearMap.IsSymmetric :=
    (hg.sub (scalar_symmetric hh _)).sub (scalar_symmetric (losses_symm ha _ _) _)
  have h := (p.complete v).capped (T:=T) (q:=fun n => q - recordPenalty (precision N k) n)
    hs (fun n => ht (t n)) (simultaneous_cost (p.records v) q (precision_pos hn k)
      (fun i => by linarith only [precision_le hn (fun i => (hk i).2) i]))
  intro σ d
  have h₁ := h σ d
  have h₂ := hp (p.localized v) σ d
  rw [hv.trace] at h₂
  change d.entropy + mean σ (compress (p.P v) (fun n =>
    (G - (D:ℂ) • H) - (D:ℂ) • losses A v (fun i => (n i).val))) ≤ _ at h₁
  rw [compress_sub,compress_scale,←channel,channel_sub,channel_scale,
    mean_sub,mean_sub,mean_scale,mean_scale] at h₁
  rw [mean_sub,mean_scale]
  linarith only [h₁,p.cost v hv d hc,mul_le_mul_of_nonneg_left h₂ hd,
    mul_le_mul_of_nonneg_left (p.error v d) hd]

theorem op_scale_zero (N : ℕ) (a : ℂ) : a • (0:Op N) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,zero_apply,smul_zero]

theorem peel_last (hv : Frame v L) (hn : 0 < N) (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (ha : Axis A) (hd : 0 ≤ D) (hg : G.toLinearMap.IsSymmetric) (hc : Cost G M)
    (ht : ∀ a : ι → ℝ, Capped (G - (D:ℂ) • losses A v a)
      (q - debit (precision N k) a)) :
    Capped G (q + (M+D)*Fintype.card ι + recordPrice (precision N k)) := by
  have hx (a : ι → ℝ) :
      Capped (G - (D:ℂ) • (0:Op N) - (D:ℂ) • losses A v a)
        (q - debit (precision N k) a) := by
    rw [op_scale_zero,sub_zero]
    exact ht _
  have hh := peel hv hn hk ha hd hg hc (zero_symm N) (Prior.zero N) hx
  rwa [op_scale_zero,sub_zero,zero_add,mul_one] at hh

end Squeezing.GraphEnergy.Sharp
