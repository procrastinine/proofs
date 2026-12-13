import Kpz.Profile.WaveIncrementContact
import Kpz.Profile.WaveEnergyRows

/-!
# Simultaneous chord bounds on the momentum fibres

For each integer width, the estimate on two real rapidities follows
from the contact identity. Continuity of the chosen analytic version
then gives the same estimate for every pair on a common set of fibres.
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

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]

def Chords (C k : ℝ) : Prop :=
  ∀ (i : RowIndex d) (m : ℕ), i.2 ≤ m → m ≤ i.2+1 → ∀ u v : ℝ,
    Integrable (fun z => ‖A.F (k,z) i u - A.F (k,z) (i.1,m) v‖^2) (κ k) ∧
    (∫ z, ‖A.F (k,z) i u - A.F (k,z) (i.1,m) v‖^2 ∂κ k) ≤
      C*Dk k^2*((i.2:ℝ)+1+|u|+|v|)^2*log (2*((i.2:ℝ)+1))*((m:ℝ)-i.2+|u-v|)^2

theorem real_chords :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : RowIndex d) (m : ℕ), i.2 ≤ m → m ≤ i.2+1 →
      ∀ u v : ℝ, ∀ᵐ k ∂brillouin,
      Integrable (fun z => ‖A.F (k,z) i u - A.F (k,z) (i.1,m) v‖^2) (κ k) ∧
      (∫ z, ‖A.F (k,z) i u - A.F (k,z) (i.1,m) v‖^2 ∂κ k) ≤
        C*Dk k^2*((i.2:ℝ)+1+|u|+|v|)^2*log (2*((i.2:ℝ)+1))*((m:ℝ)-i.2+|u-v|)^2 := by
  obtain ⟨B,hB,h⟩ := Contact.distance S hS J.hermitian J.traceless
  refine ⟨Contact.constant Q B,Contact.constant_pos Q hB,?_⟩
  intro i m hm hm' u v
  let R := exteriorRectangle (row_height i) (i.2+1)
  let R' := exteriorRectangle (row_height i) (m+1)
  have hv (i : RowIndex d) (u : ℝ) : ∀ᵐ p ∂brillouin ⊗ₘ κ,
      J.spectrum.coefficient (rectangularRows S hS i u (qv Q 0)) p = A.F p i u := by
    rw [← J.normalized]
    filter_upwards [J.coefficient_row i u,A.agree i u] with p hp ha
    exact hp.trans ha.symm
  have he := h _ _ _ _ _ R R' (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _)
    (by omega) (by omega) u v
  have h₀ := Contact.row_difference S hS R R' (Nat.succ_pos _) (row_height_lt i)
    J.hermitian J.traceless (Nat.succ_pos _) (by omega) (by omega) u v he
    (D := J.spectrum) (F := fun p => A.F p i u) (G := fun p => A.F p (i.1,m) v)
    ((J.diagonal i u).stable _ J.spectrum.charge)
    ((J.diagonal (i.1,m) v).stable _ J.spectrum.charge)
    (hv i u) (hv (i.1,m) v)
  simpa only [Nat.cast_succ,add_sub_add_right_eq_sub] using h₀

theorem chords_simultaneous :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ k ∂brillouin, A.Chords C k := by
  obtain ⟨C,hC,h⟩ := A.real_chords
  refine ⟨C,hC,ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ?_⟩
  by_cases h₀ : i.2 ≤ m ∧ m ≤ i.2+1
  · let f := fun (k : ℝ) (y : ℝ × ℝ) (z : Ω) =>
      ‖A.F (k,z) i y.1 - A.F (k,z) (i.1,m) y.2‖^2
    let b := fun (k : ℝ) (y : ℝ × ℝ) =>
      C*Dk k^2*((i.2:ℝ)+1+|y.1|+|y.2|)^2*log (2*((i.2:ℝ)+1))*((m:ℝ)-i.2+|y.1-y.2|)^2
    have hm (k : ℝ) (y : ℝ × ℝ) : Measurable (f k y) := by
      have hm' (j : RowIndex d) (u : ℝ) : Measurable (fun z => A.F (k,z) j u) :=
        (A.measurable_fibre k j).comp measurable_prodMk_right
      exact ((hm' i y.1).sub (hm' (i.1,m) y.2)).norm.pow_const 2
    have hc (k : ℝ) (z : Ω) : Continuous (fun y => f k y z) := by
      have hc' (j : RowIndex d) : Continuous (fun u : ℝ => A.F (k,z) j u) :=
        (A.phase j (k,z)).analytic.continuousOn.comp_continuous
          Complex.continuous_ofReal strip_real
      exact (((hc' i).comp continuous_fst).sub ((hc' (i.1,m)).comp continuous_snd)).norm.pow _
    have hb (k : ℝ) : Continuous (b k) := by unfold b; fun_prop
    have hh := simultaneous_bound (μ := brillouin) (fun k => κ k) f b (fun _ => univ) hm
      (fun _ _ _ => sq_nonneg _) hc hb (fun _ => isOpen_univ)
      (fun y => (h i m h₀.1 h₀.2 y.1 y.2).mono fun k hk _ => hk)
    filter_upwards [hh] with k hk _ _ u v
    exact hk (u,v) (mem_univ _)
  exact .of_forall fun _ hm hm' => (h₀ ⟨hm,hm'⟩).elim

end Continuation
end JointRows
end Kpz.Profile.Cut
