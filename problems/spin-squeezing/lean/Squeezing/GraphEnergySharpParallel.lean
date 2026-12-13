module

public import Squeezing.GraphEnergySharpPanel

@[expose] public section

/-!
# Local cost of a simultaneous measurement

The sum of squared mode coefficients at a site determines the perturbation
there. Summing over sites gives exactly the number of modes.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Single} {σ T : Op N} {v : ι → Fin N → ℝ} {L D : ℝ}

def leverage (v : ι → Fin N → ℝ) (i : Fin N) := Real.sqrt (∑ a, v a i ^ 2)

omit [DecidableEq ι] in
theorem leverage_sq (v : ι → Fin N → ℝ) (i : Fin N) :
    leverage v i ^ 2 = ∑ a, v a i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
theorem Frame.trace (h : Frame v L) :
    ∑ i, leverage v i ^ 2 = (Fintype.card ι:ℝ) := by
  simp only [leverage_sq]
  rw [Finset.sum_comm]
  simp only [h.unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

namespace Panel
variable (p : Panel N A) (v : ι → Fin N → ℝ)

theorem response {y : Fin (2^N) → ι → ℝ}
    (h : ∀ k i, row A (v i) (T (p.b k)) = (y k i:ℂ) • T (p.b k)) :
    channel (p.P v) T - T = T * Velocity.spectral p.b
      (fun k => (∑ n : p.Record v, amplitude n (p.coordinates v k) * amplitude n (y k))-1) := by
  apply basis_ext p.b
  intro k
  rw [sub_apply,mul_apply_eq_comp,Velocity.spectral_level,map_smul,Complex.ofReal_sub,
    Complex.ofReal_one,sub_smul,one_smul,channel,compress,sum_apply,
    Complex.ofReal_sum,Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp,p.level,map_smul,map_smul,p.act v (h k),
    smul_smul,Complex.ofReal_mul]

theorem shift (hl : 0 ≤ L)
    (h : ∀ k, ∃ y : ι → ℝ, (∀ i, row A (v i) (T (p.b k)) = (y i:ℂ) • T (p.b k)) ∧
      ∑ i, (p.coordinates v k i-y i)^2 ≤ L) :
    ‖channel (p.P v) T - T‖ ≤ ‖T‖*(8*L) := by
  have hh (k) : ∃ y : ι → ℝ, (∀ i, row A (v i) (T (p.b k)) = (y i:ℂ) • T (p.b k)) ∧
      (∑ i, (p.coordinates v k i-y i)^2) ≤ L ∧ ∀ i, grid (y i) ⊆ p.records v i := by
    by_cases hz : T (p.b k) = 0
    · exact ⟨p.coordinates v k,fun i => by rw [hz,map_zero,smul_zero],by simpa using hl,
        p.covered v k⟩
    obtain ⟨y,hy,he⟩ := h k
    exact ⟨y,hy,he,fun i => (p.read (v i)).supported (hy i) hz⟩
  choose y hy he hc using hh
  rw [p.response v hy]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Velocity.spectral_norm _ (by positivity) fun k =>
    (amplitude_overlap (p.covered v k) (hc k)).trans (by gcongr; exact he k)

theorem localized : Localized (p.P v) (leverage v) := by
  refine ⟨p.complete v,?_,?_⟩
  · intro B hb i
    refine le_trans (p.shift v (L:=leverage v i^2) (sq_nonneg _) ?_) ?_
    · intro k
      obtain ⟨t,ht,hs⟩ := (p.config k).change p.axis hb i
      refine ⟨fun a => value (v a) t,fun a => ht.level _,?_⟩
      rw [leverage_sq]
      exact Finset.sum_le_sum fun a _ => hs (v a)
    linarith only [mul_le_mul_of_nonneg_right (hb.site_norm i) (sq_nonneg (leverage v i))]
  intro B C hb hc i j
  refine le_trans (p.shift v (L:=2*(leverage v i ^ 2 + leverage v j ^ 2))
    (by positivity) ?_) ?_
  · intro k
    obtain ⟨t,ht,hs⟩ := (p.config k).change p.axis hc j
    obtain ⟨u,hu,hw⟩ := ht.change p.axis hb i
    refine ⟨fun a => value (v a) u,fun a => hu.level _,?_⟩
    rw [leverage_sq,leverage_sq,←Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [coordinates]
    linarith only [hs (v a),hw (v a),
      sq_nonneg (value (v a) (p.m k) - 2*value (v a) t + value (v a) u)]
  have hn := (norm_mul_le _ _).trans
    (mul_le_mul (hb.site_norm i) (hc.site_norm j) (norm_nonneg _) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right hn
    (add_nonneg (sq_nonneg (leverage v i)) (sq_nonneg (leverage v j)))]

theorem cost (hv : Frame v L) (d : Density σ) (hc : Cost T D) :
    mean σ T ≤ mean σ (channel (p.P v) T) + D * Fintype.card ι := by
  simpa only [hv.trace] using hc.mean_le d (p.localized v)

end Panel

end Squeezing.GraphEnergy.Sharp
