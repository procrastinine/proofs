import Kpz.Profile.WaveContactRowCost
import Kpz.Profile.WaveContactWeight
import Kpz.Profile.WaveIncrementRows
import Kpz.Profile.LimitDiagonal

/-!
# Comparing arbitrary rectangular rows on a momentum fibre

The normalized charge fixes the norm of the probe, and the gradient
identity identifies a squared chord with a change of cut vectors.
These two facts transfer the dimension estimates from the finite
matrix exchange to the physical spectral law.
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


variable [IsMarkovKernel κ]



lemma normalized_square (J : JointRows hS q Q κ) : trace (Qᴴ*Q) = d := by
  have ht : conj (trace (Q*Q)) = trace (Q*Q) := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,J.hermitian.eq]
  rw [J.hermitian.eq,← RCLike.conj_eq_iff_re.mp ht,RCLike.re_to_complex,
    J.spectrum.trace_square J.hermitian]
  simp

section
omit [IsMarkovKernel κ]

def rowVector (_J : JointRows hS q Q κ) (i : RowIndex d) (u : ℝ) :=
  Innovation.cut (exteriorRectangle (row_height i) (i.2+1)) S hS
    (Nat.succ_pos _) (row_height_lt i) Q u

lemma row_gradient (J : JointRows hS q Q κ) (i : RowIndex d) (u : ℝ) :
    qv Q 0 - rectangularRows S hS i u (qv Q 0) =
      J.rowVector i u - Sh (-1) (J.rowVector i u) :=
  gate_gradient _ (Innovation.charge (exteriorRectangle (row_height i) (i.2+1))
    S hS (Nat.succ_pos _) (row_height_lt i) J.hermitian J.traceless u).comm

lemma row_centered (J : JointRows hS q Q κ) (i : RowIndex d) (u : ℝ) : J.rowVector i u ∈ H0 :=
  bn_centered _ ((exteriorRectangle (row_height i) (i.2+1)).trace_action_zero
    (row_height_lt i).le J.traceless) _

lemma row_predicted (J : JointRows hS q Q κ) (i : RowIndex d) (u : ℝ) :
    Predicted (Increment.weight (↑(i.1.val+1)) (↑(i.2+1)) u) (J.rowVector i u) :=
  Contact.predicted_cut S hS (exteriorRectangle (row_height i) (i.2+1))
    (Nat.succ_pos _) (row_height_lt i) J.hermitian J.traceless (Nat.succ_pos _) u

end

namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)

omit [IsMarkovKernel κ] in
lemma on_rows (i : RowIndex d) (u : ℝ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ,
      J.spectrum.coefficient (rectangularRows S hS i u (qv Q 0)) p = A.F p i u := by
  rw [← J.normalized]
  filter_upwards [J.coefficient_row i u,A.agree i u] with p hp ha
  exact hp.trans ha.symm

theorem row_distance (i j : RowIndex d) (u v : ℝ) {B : ℝ}
    (h₁ : i.2+1+(i.1.val+1) ≤ j.2+1+(j.1.val+1))
    (h₂ : j.2+1+(j.1.val+1) ≤ 2*(i.2+1)) (hb : 64*d ≤ B)
    (hc : ‖J.rowVector i u - J.rowVector j v‖^2 ≤
      B * ((↑(j.2+1):ℝ)+↑(j.1.val+1)-(↑(i.2+1)+↑(i.1.val+1))+|u-v|)^2) :
    ∀ᵐ k ∂brillouin, Integrable (fun z => ‖A.F (k,z) i u - A.F (k,z) j v‖^2) (κ k) ∧
      (∫ z, ‖A.F (k,z) i u - A.F (k,z) j v‖^2 ∂κ k) ≤
        500*B*Dk k^2*((↑(i.2+1):ℝ)+max |u| |v|)^2 *
          ((↑(j.2+1):ℝ)+↑(j.1.val+1)-(↑(i.2+1)+↑(i.1.val+1))+|u-v|)^2 := by
  have ham (i : RowIndex d) (u : ℝ) :
      rectangularRows S hS i u (qv Q 0) ∈ J.spectrum.space :=
    (J.diagonal i u).stable _ J.spectrum.charge
  have hcm (i : RowIndex d) (u : ℝ) : J.rowVector i u ∈ J.spectrum.space :=
    ChargeSpectrum.gradient_mem (ham i u) J.spectrum.charge
      (J.row_centered i u) (J.row_gradient i u)
  have he : rectangularRows S hS j v (qv Q 0) - rectangularRows S hS i u (qv Q 0) =
      J.rowVector i u - J.rowVector j v - Sh (-1) (J.rowVector i u - J.rowVector j v) := by
    rw [map_sub,sub_sub_sub_comm,← J.row_gradient,← J.row_gradient]
    abel
  have hd := ChargeSpectrum.gradient_density (ham i u) (ham j v)
    (Submodule.sub_mem _ (J.row_centered i u) (J.row_centered j v)) he
    (F := fun p => A.F p i u) (G := fun p => A.F p j v) (A.on_rows i u) (A.on_rows j v)
  have ht := ChargeSpectrum.predicted_density (hcm i u) (hcm j v)
    (J.row_predicted i u) (J.row_predicted j v)
    (Contact.cut_variance S hS (exteriorRectangle (row_height j) (j.2+1))
      (Nat.succ_pos _) (row_height_lt j) J.hermitian J.traceless (Nat.succ_pos _) v)
  rw [J.spectrum.trace_square J.hermitian,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  filter_upwards [hd,ht] with k hk hk'
  have hm := Contact.multiplier_long (Nat.cast_nonneg (i.2+1))
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by exact_mod_cast h₁)
    (by exact_mod_cast h₂) (Nat.cast_nonneg _) hb (sq_nonneg _) hc
  simp_rw [norm_sub_rev (A.F _ i _) (A.F _ j _)]
  exact ⟨hk.1,hk.2.trans_le ((mul_le_mul_of_nonneg_left (hk'.trans hm)
    (sq_nonneg _)).trans_eq (by ring))⟩

end Continuation
end JointRows
end Kpz.Profile.Cut
