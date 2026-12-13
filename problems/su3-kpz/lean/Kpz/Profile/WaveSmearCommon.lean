import Kpz.Profile.WaveSmearPolynomial
import Kpz.Profile.WaveCommonIntegrals

/-!
# A common set of momenta for the endpoint estimate

After fixing the radius and distance to fusion, the same momentum
set works for every row, every interval of length at most one and
every bounded measurable weight. This allows the weight itself to
be chosen after examining the momentum fibre.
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


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} {A : J.Continuation}


open Smear

variable {M C c t η : ℝ} {m : ℕ}

attribute [local irreducible] pairPhase fused F

lemma endpoint_measurable (A : J.Continuation) (i : RowIndex d) (t k : ℝ) :
    Measurable (fun r : Ω × ℝ => A.pairPhase (k,r.1) i r.2 t - A.fused (k,r.1) i r.2) := by
  have hf := (A.measurable_pairPhase i t).sub (A.measurable_fused i)
  have hg : Measurable (fun r : Ω × ℝ => (r.2,k,r.1)) :=
    measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
  exact hf.comp hg

lemma endpoint_bounded (A : J.Continuation) (i : RowIndex d)
    (ht : t ∈ Ico (0:ℝ) 1) (k : ℝ) (z : Ω) (u : ℝ) :
    ‖A.pairPhase (k,z) i u t - A.fused (k,z) i u‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [A.pairPhase_norm _ _ _ (interior_parameter ht)]
  exact (add_le_add le_rfl (A.fused_bound (k,z) i u)).trans_eq (by norm_num)

theorem Smearing.simultaneous [IsMarkovKernel κ] (hg : A.Smearing C c m) (hM : 1 ≤ M)
    (ht : t ∈ Ico (0:ℝ) 1) (hη : 0 < η) (hη' : η ≤ 1) (h : 1-t ≤ η^m) :
    ∀ᵐ k ∂brillouin, ∀ i : RowIndex d, Dk k^2 ≤ c/(((i.2:ℝ)+1+M)^2) →
      ∀ (a b : ℝ) (f : ℝ → ℂ), -M ≤ a → b ≤ M → b-a ≤ 1 →
        Measurable f → (∀ u ∈ Icc a b, ‖f u‖ ≤ 1) →
        (∫ z, ‖∫ u in Icc a b, f u *
          (A.pairPhase (k,z) i u t - A.fused (k,z) i u)‖^2 ∂κ k) ≤
          C * Dk k^2 * ((i.2:ℝ)+1+M)^m * η := by
  refine ae_all_iff.mpr fun i => ?_
  exact simultaneous_windows (μ := brillouin) (fun k => κ k)
    (fun k z u => A.pairPhase (k,z) i u t - A.fused (k,z) i u)
    (fun k => C * Dk k^2 * ((i.2:ℝ)+1+M)^m * η)
    (fun k => Dk k^2 ≤ c/(((i.2:ℝ)+1+M)^2)) M (endpoint_measurable A i t)
    (endpoint_bounded A i ht)
    (fun a b f ha hb' hw' hm hf => hg i M a b t η f hM ha hb' hw' hm hf ht hη hη' h)

end Continuation
end JointRows
end Kpz.Profile.Cut
