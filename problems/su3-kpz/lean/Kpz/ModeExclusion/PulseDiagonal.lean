import Kpz.ModeExclusion.PulseChange

/-!
# Signed samples and rectangular cuts in a common spectrum
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

open scoped InnerProductSpace
open Finset
namespace Kpz.ModeExclusion.Quantum

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
variable {D : ChargeSpectrum Q κ} {w z : Hs d} {c : ℂ}
    {T R : Hs d →L[ℂ] Hs d} {h : ℝ × Ω → ℂ}
open Poisson
variable {X : Type} {i : Fin n} {idx : X → RowIndex d × Bool}
    {v₀ : X → ℝ} {active : Set X}

omit [IsMarkovKernel κ] in
lemma diagonal_selected (J : JointRows hS q Q κ)
    (idx : X → RowIndex d × Bool) (v₀ : X → ℝ) (active : Set X) (b : X) :
    Diagonal J.spectrum ((selected hS idx v₀ active).row b)
      (fun p => J.field active idx v₀ p b) := by
  by_cases hb : b ∈ active
  · simpa only [selected,JointRows.field,ite_eq_left hb] using J.signed_diagonal (idx b) (v₀ b)
  · simp only [selected,JointRows.field,ite_eq_right hb]
    exact Diagonal.id J.spectrum

omit [IsMarkovKernel κ] in
theorem diagonal_sample (J : JointRows hS q Q κ)
    (idx : X → RowIndex d × Bool) (v₀ : X → ℝ) (active : Set X) (b : Sample X) :
    Diagonal J.spectrum ((selected hS idx v₀ active).transform (rows b.1 b.2))
      (fun p => sampleProduct (J.field active idx v₀ p) b) := by
  let F := selected hS idx v₀ active
  let L := (rows b.1 b.2).reverse
  have hd : ∀ z ∈ L, Diagonal J.spectrum (F.row z) (fun p => J.field active idx v₀ p z) :=
    fun z _ => diagonal_selected J idx v₀ active z
  refine (Diagonal.list (L:=L) (R:=F.row) (f:=fun z p => J.field active idx v₀ p z) hd).congr
    (.of_forall fun p => ?_)
  simp only [L,rows,List.map_reverse,List.prod_reverse,List.map_ofFn,List.prod_ofFn,sampleProduct]
  exact Fin.prod_univ_eq_prod_range (fun i => J.field active idx v₀ p (b.2 i)) b.1

omit [IsMarkovKernel κ] in
lemma diagonal_physical (hJ : J.Physical) (N t : ℝ) :
    Diagonal J.spectrum (Kpz.Setting.U (N^3*t)) (J.dynamics N 0 t) := by
  refine (hJ.time _).congr (.of_forall fun p => ?_)
  rw [JointRows.dynamics,zero_mul,zero_add,Angle.unit]
  rw [show t*(N^3*J.ω p) = (N^3*t)*J.ω p by ring,Complex.ofReal_mul (N^3*t)]

omit [IsMarkovKernel κ] in
lemma normalized_spin (J : JointRows hS (S.V.T i) Q κ) :
    qv (S.V.T i) 0 = ((Real.sqrt S.V.cT:ℝ):ℂ) • qv Q 0 := by
  have he : chi (S.V.T i) = S.V.cT := by
    apply Complex.ofReal_injective
    rw [←Microscopic.site_chi (S.V.herm i) 0,S.V.trace_orth,ite_eq_left rfl]
  rw [←J.normalized,ev,he,smul_inv_smul₀]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr S.cV_pos).ne'

omit [IsMarkovKernel κ] in
theorem sample_signal (J : JointRows hS (S.V.T i) Q κ)
    (idx : X → RowIndex d × Bool) (v₀ : X → ℝ) (active : Set X) (b : Sample X) :
    CutSignal J.spectrum ((Real.sqrt S.V.cT:ℝ):ℂ)
      ((selected hS idx v₀ active).spin (rows b.1 b.2) i)
      (fun p => sampleProduct (J.field active idx v₀ p) b) := by
  have h := (selected hS idx v₀ active).valid_word (rows b.1 b.2)
  exact diagonal_signal (diagonal_sample J idx v₀ active b)
    (fun p => norm_sampleProduct (J.field_unit _ _ _ p) b)
    (h.centered i) (normalized_spin J) (h.gradient i)

end Kpz.ModeExclusion.Quantum
