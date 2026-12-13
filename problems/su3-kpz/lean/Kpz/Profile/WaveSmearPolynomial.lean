import Kpz.Profile.WaveSmearFibre
import Kpz.Profile.WaveSmearScale

/-!
# A polynomial distance from the edge of the strip

The estimate is uniform over bounded measurable weights on intervals
of length at most one. The exponent governing the necessary distance
to fusion depends only on the order of the singularity in the mixed
trace away from equal rapidities.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace Smear

def MixedPolynomial (q : Matrix (Fin d) (Fin d) ℂ) (C : ℝ) (m : ℕ) : Prop :=
  ∀ (i : RowIndex d) (t y ε : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1),
    t ≤ y → 0 < ε → ε ≤ 1 → ∀ u v : ℝ, ε ≤ |u-v| → |u-v| ≤ 1 →
      ‖⟪cutDifference q i u t y (interior_parameter ht).le (interior_parameter hy).le,
        cutDifference q i v t y (interior_parameter ht).le (interior_parameter hy).le⟫_ℂ‖ ≤
        C * ((i.2:ℝ)+1)^m * (1/ε)^m * |t-y|

lemma MixedPolynomial.bound {C K η t : ℝ} {m : ℕ} (hg : MixedPolynomial q C m)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (i : RowIndex d)
    (ht : t ∈ Ico (0:ℝ) 1) (hη : 0 < η) (hη' : η ≤ 1) (h : 1-t ≤ η^(2*(m+1)+2)) :
    Separated q i t ((C+K)*((i.2:ℝ)+1)^(m+1)) η ht := by
  intro y hy hty u v hu hv
  exact (hg i t y (η^2) ht hy hty (by positivity) (pow_le_one₀ hη.le hη') u v hu hv).trans
    (sep_bound hC hK (by simp) hη hη' h hty hy.2.le)

end Smear

namespace JointRows
namespace Continuation

open Smear

variable {J : JointRows hS q Q κ} (A : J.Continuation)

def Smearing (C c : ℝ) (m : ℕ) : Prop :=
  ∀ (i : RowIndex d) (M a b t η : ℝ) (f : ℝ → ℂ),
    1 ≤ M → -M ≤ a → b ≤ M → b-a ≤ 1 → Measurable f → (∀ u ∈ Icc a b, ‖f u‖ ≤ 1) →
    t ∈ Ico (0:ℝ) 1 → 0 < η → η ≤ 1 → 1-t ≤ η^m →
    ∀ᵐ k ∂brillouin, Dk k^2 ≤ c/(((i.2:ℝ)+1+M)^2) →
      (∫ z, ‖∫ u in Icc a b, f u *
        (A.pairPhase (k,z) i u t - A.fused (k,z) i u)‖^2 ∂κ k) ≤
        C * Dk k^2 * ((i.2:ℝ)+1+M)^m * η

theorem smearing_of_mixed [IsMarkovKernel κ] (hJ : J.Physical) (hq : trace q = 0)
    {C : ℝ} {m : ℕ} (hC : 1 ≤ C) (hg : MixedPolynomial Q C m) :
    ∃ D c : ℝ, 1 ≤ D ∧ 0 < c ∧ c ≤ 1 ∧ A.Smearing D c (2*(m+1)+2) := by
  obtain ⟨K,c,hK,hc,hc',hr⟩ := rates J.traceless
  have hK' : 0 < K := by linarith
  have hC' : 0 < C := by linarith
  refine ⟨1+96*π*(C+K)^2/c,c,le_add_of_nonneg_right (by positivity),hc,hc',?_⟩
  intro i M a b t η f hM ha hb hw hm hf ht hη hη' h
  have hs : 1 ≤ (i.2:ℝ)+1 := by simp
  have hM' : 0 < M := by linarith
  have hρ : 0 < c/(((i.2:ℝ)+1+M)^2) := by positivity
  have hρ' : c/(((i.2:ℝ)+1+M)^2) ≤ 1 :=
    (div_le_self hc.le (one_le_pow₀ (by linarith : 1 ≤ (i.2:ℝ)+1+M))).trans hc'
  have hB : K*((i.2:ℝ)+1) ≤ (C+K)*((i.2:ℝ)+1)^(m+1) :=
    mul_le_mul (by linarith) (le_self_pow₀ hs (Nat.succ_ne_zero _)) (by positivity) (by positivity)
  have hz := A.smear_estimate hJ hq (hg.bound hC hK i ht hη hη' h)
    (by positivity) hη hρ hρ' ((hr i M hM).mono hρ hB)
    (show Window a b M f from ⟨ha,hb,hw,hm,hf⟩)
  filter_upwards [hz] with k hk hk'
  exact (hk hk').trans (scale_final hC hK hs hM hc hη)

end Continuation
end JointRows
end Kpz.Profile.Cut
