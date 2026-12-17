import Kpz.ThermalTransport.AdjointWave

/-!
# The local test at packet length t²

To estimate the mixed correlation one may use a local approximation O
of the current acted on by the product and its adjoint. The previous
gain appears only in the norm of the finite test. After multiplying
the error of the approximation by the original current bound, the
remaining estimate is exactly the static Fourier series tested against
the finite wave.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped InnerProductSpace InnerProduct

namespace Kpz.ThermalTransport.GibbsLimit.PhysicalCut

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {G : GibbsLimit η β} {q : One d}
    (R : ℕ → G.PhysicalCut q)

theorem spatial_product (P : List (ℕ × ℕ)) (m : ℤ) (v : G.form.H) :
    G.form.T m (prodOp (operator R) P v) = prodOp (operator R) P (G.form.T m v) := by
  have h : Commute (G.form.T m).toContinuousLinearMap (prodOp (operator R) P) :=
    commute_prodOp P (fun p _ => ContinuousLinearMap.ext (fun z => (R p.1).spatial m z))
  exact DFunLike.congr_fun h.eq v

theorem spatial_pow (s n : ℕ) (m : ℤ) (v : G.form.H) :
    G.form.T m (((R s).T^n) v) = ((R s).T^n) (G.form.T m v) := by
  have h : Commute (G.form.T m).toContinuousLinearMap (R s).T :=
    ContinuousLinearMap.ext (fun z => (R s).spatial m z)
  exact DFunLike.congr_fun (h.pow_right n).eq v

/-- The local observable to be tested after a product of old averages. -/
def twoSided (P : List (ℕ × ℕ)) :=
  ((prodOp (operator R) P)†) (applied R P)

/-- This condition contains only a local approximation error and a
single Fourier sum against the new sweeps. The norm of the wave used
in the test may use the previous gain a². -/
def LocalEstimate (M D : ℝ) (e U : ℕ) : Prop :=
  ∀ (P : List (ℕ × ℕ)) (a N s t : ℕ), Valid P → 1 ≤ a → 1 ≤ N → 1 ≤ s →
    1 ≤ t → 1 + cost P ≤ U → a^2 * N ≤ U → s ≤ U → t ≤ s →
    (1 + (cost P:ℝ)) * D^2 ≤ (t:ℝ)^2 →
    D * t ≤ s → D * (N:ℝ)^e ≤ s →
    ∃ (O : Loc d) (δ : ℝ),
      (∀ k W, ‖G.equilibrium.packet k W (twoSided R P - G.form.embed O)‖ ≤ δ) ∧
      ∀ n : ℕ, D ≤ n → n < N → ∀ k,
        ‖G.equilibrium.wave (G.form.embed O) k (t^2)‖ ≤
          (t:ℝ) * (Real.sqrt (M / (a:ℝ)^2) + δ) →
        let y := ((R s).T^n) (G.normalizedCurrent q)
        Summable (fun m => ⟪G.equilibrium.wave (G.form.embed O) k (t^2),G.form.T m y⟫_ℂ) ∧
        ‖G.equilibrium.window (G.form.embed O) y k (t^2)‖ + δ * Real.sqrt M ≤
          D * (N:ℝ)^e / ((a:ℝ) * t) + (U:ℝ)⁻¹

variable {R}

theorem LocalEstimate.estimate {M D : ℝ} {e U : ℕ} (h : LocalEstimate R M D e U)
    (hm : ∀ s t, 1 ≤ s → 1 ≤ t → Commute (R s).T (R t).T)
    (hx : ∀ k, ∀ᶠ W in atTop, ‖G.equilibrium.packet k W (G.normalizedCurrent q)‖^2 ≤ M) :
    Estimate R M D e U := by
  intro P a N s t hg ha hn hs ht hb hu hsu hts hy hcost h₁ h₂
  obtain ⟨O,δ,ho,hw⟩ := h P a N s t hg ha hn hs ht hb hu hsu hts hcost h₁ h₂
  intro n hn₁ hn₂ k ε hε
  have hcomm : Commute ((R s).T^n) (prodOp (operator R) P) :=
    (commute_prodOp P (T := operator R) (fun p hp => hm s p.1 hs (hg p hp).1)).pow_left n
  have hnorm := norm_prodOp_le_one (operator R) (fun j _ => (R j).contraction) P hg
  have ht' := G.equilibrium.test_norm (M := prodOp (operator R) P) (x := G.normalizedCurrent q)
    (O := G.form.embed O) (spatial_product R P) hnorm k (t^2) (hy k (t^2)) (ho k (t^2))
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at ht'
  obtain ⟨hsm,hbound⟩ := hw n hn₁ hn₂ k ht'
  have hcur := (hx k).mono (fun W hW => Real.le_sqrt_of_sq_le hW)
  have he := G.equilibrium.localize (M := prodOp (operator R) P) (T := (R s).T^n)
    (x := G.normalizedCurrent q) (O := G.form.embed O) (spatial_product R P)
    (spatial_pow R s n) (norm_pow_le_one _ (R s).contraction n) hcomm k
    (show 0 < t^2 by positivity) hcur (Eventually.of_forall (ho k)) hsm le_rfl hε
  exact he.mono fun _ hW => hW.trans (add_le_add_left hbound _)

end Kpz.ThermalTransport.GibbsLimit.PhysicalCut

