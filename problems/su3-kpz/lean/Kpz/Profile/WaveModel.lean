import Kpz.Profile.WaveRectangleRows
import Kpz.Profile.WaveConditional

/-!
# A common spectral representation of the rectangular rows

The representation has one momentum coordinate and one frequency
coordinate. Each rectangular row acts by a unit multiplier on the
charge subspace. Since this subspace is invariant under the adjoints,
the multiplier for the opposite orientation is its complex conjugate.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily
variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}

lemma Diagonal.adjoint {D : ChargeSpectrum Q κ} {T : Hs d →L[ℂ] Hs d}
    {F : ℝ × Ω → ℂ} (h : Diagonal D T F)
    (ha : ∀ v, v ∈ D.space → ContinuousLinearMap.adjoint T v ∈ D.space)
    (ht : T ∈ unitary (Hs d →L[ℂ] Hs d)) (hu : ∀ p, ‖F p‖ = 1) :
    Diagonal D (ContinuousLinearMap.adjoint T) (fun p => conj (F p)) := by
  refine ⟨ha,fun v => ?_⟩
  let w : D.space := ⟨_,ha v.val v.2⟩
  have he : (⟨T w.val,h.stable _ w.2⟩ : D.space) = v := by
    apply Subtype.ext
    change (T * star T) v.val = v.val
    rw [ht.2]
    rfl
  filter_upwards [h.action w] with p hp
  rw [he] at hp
  have hunit : conj (F p) * F p = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
  rw [hp,← mul_assoc,hunit,one_mul]

structure JointRows (hS : IsDefiningSU S) (q Q : Matrix (Fin d) (Fin d) ℂ)
    (κ : Kernel ℝ Ω) where
  normalized : ev q = qv Q 0
  hermitian : Q.IsHermitian
  traceless : trace Q = 0
  spectrum : ChargeSpectrum Q κ
  ω : ℝ × Ω → ℝ
  frequency : Measurable ω
  marginal : ∀ᵐ k ∂brillouin, (κ k).map (fun z => ω (k,z)) = Sk q k
  F : ℝ × Ω → RowIndex d → ℝ → ℂ
  measurable : Measurable (fun p : (ℝ × Ω) × (RowIndex d × ℝ) => F p.1 p.2.1 p.2.2)
  unit : ∀ p i u, ‖F p i u‖ = 1
  diagonal : ∀ i u, Diagonal spectrum (rectangularRows S hS i u) (fun p => F p i u)
  reducing : ∀ i u v, v ∈ spectrum.space →
    ContinuousLinearMap.adjoint (rectangularRows S hS i u) v ∈ spectrum.space

namespace JointRows

variable (J : JointRows hS q Q κ)

def signed (p : ℝ × Ω) (i : RowIndex d × Bool) (u : ℝ) :=
  if i.2 then J.F p i.1 u else conj (J.F p i.1 u)

theorem signed_measurable :
    Measurable (fun z : (ℝ × Ω) × ((RowIndex d × Bool) × ℝ) =>
      J.signed z.1 z.2.1 z.2.2) := by
  have h : Measurable (fun z : (ℝ × Ω) × ((RowIndex d × Bool) × ℝ) =>
      J.F z.1 z.2.1.1 z.2.2) :=
    J.measurable.comp (measurable_fst.prodMk
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  apply Measurable.ite _ h
  · exact Complex.continuous_conj.measurable.comp h
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

theorem signed_unit (p : ℝ × Ω) (i : RowIndex d × Bool) (u : ℝ) :
    ‖J.signed p i u‖ = 1 := by
  unfold signed
  split <;> simp [J.unit]

theorem signed_diagonal (i : RowIndex d × Bool) (u : ℝ) :
    Diagonal J.spectrum (orientedRow (rectangularRows S hS) i u)
      (fun p => J.signed p i u) := by
  obtain ⟨i,b⟩ := i
  cases b
  · have hu : rectangularRows S hS i u ∈ unitary (Hs d →L[ℂ] Hs d) := by
      obtain ⟨ι,_,_,_,G,_,h⟩ := rectangularRows_real S hS i
      rw [(h u).1]
      exact (h u).2.tracial
    exact (J.diagonal i u).adjoint (J.reducing i u) hu (fun p => J.unit p i u)
  · exact J.diagonal i u

end JointRows

end Kpz.Profile.Cut
