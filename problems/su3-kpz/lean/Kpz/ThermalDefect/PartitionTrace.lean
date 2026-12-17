import Kpz.ThermalDefect.TraceTest

/-!
# Finite Gibbs weights as register tests

An arbitrary physical Hamiltonian at the far end is common to
the three traces. This makes the normalizations cancel, even
for a trace decomposition given by a singular limit.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}


variable {E B : Type} [Fintype E] [DecidableEq E] {p : ℝ}

def TraceTest.thermal (η : Bond d) (n : ℕ) : TraceTest Unit d (Cfg d (n+1)) where
  eval A := weight (inserted η (A ()) n) 1
  continuous α := by
    intro _ _
    have he : Continuous (NormedSpace.exp (𝔸:=Joint α d (n+1))) :=
      (show Differentiable ℂ (NormedSpace.exp (𝔸:=Joint α d (n+1))) from fun z =>
        (NormedSpace.exp_analytic z).differentiableAt).continuous
    have h : Continuous (fun A : Unit → Term α d => inserted η (A ()) n) :=
      continuous_const.add
        ((thA (α:=α) (d:=d) (0:Fin (n+1))).toLinearMap.toContinuousLinearMap.continuous.comp
          (continuous_apply ()))
    simp only [ThermalState.weight,one_smul]
    exact he.comp h.neg
  natural h := intertwine_weight (intertwine_end (h ()) η n)

lemma TraceTest.thermal_trace [Nonempty ι] (η : Bond d) (n : ℕ) (X : Term ι d) :
    single η 1 X n =
      (Fintype.card (Cfg d (n+1)):ℂ) / partition (η.HZ 0 (n+1)) 1 *
        ntr ((thermal η n).eval (fun _ => X)) := by
  have ha : (Fintype.card ι:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : (Fintype.card (Cfg d (n+1)):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he := partition_ne_zero _ 1 (η.HZ_conjTranspose 0 (n+1))
  change partition (inserted η X n) 1 / partition (free η ι n) 1 =
    _ * ((Fintype.card (ι × Cfg d (n+1)):ℂ)⁻¹ * partition (inserted η X n) 1)
  rw [free_partition,Fintype.card_prod,Nat.cast_mul]
  field_simp

variable [Nonempty ι] [Nonempty κ] [Nonempty μ]

def PartitionTrace (X : Term ι d) (Y : Term κ d) (Z : Term μ d) (p : ℝ) : Prop :=
  TraceSplit (fun _ : Unit => X) (fun _ => Y) (fun _ => Z) p

theorem PartitionTrace.single_eq (h : PartitionTrace X Y Z p) (η : Bond d) (n : ℕ) :
    single η 1 X n = p * single η 1 Y n + (1-(p:ℂ)) * single η 1 Z n := by
  simp only [TraceTest.thermal_trace, h (TraceTest.thermal η n)]
  ring

theorem PartitionTrace.limit_eq (h : PartitionTrace X Y Z p) (η : Bond d) :
    limit η 1 X = p * limit η 1 Y + (1-(p:ℂ)) * limit η 1 Z := by
  refine tendsto_nhds_unique (single_limit η 1 X) ?_
  rw [funext (h.single_eq η)]
  exact ((single_limit η 1 Y).const_mul (p:ℂ)).add
    ((single_limit η 1 Z).const_mul (1-(p:ℂ)))

omit [NeZero d] in
theorem Exact.partition_trace (h : Exact X Y Z)
    (hp : (Fintype.card κ:ℝ) = p * Fintype.card ι) :
    PartitionTrace X Y Z p :=
  TraceSplit.of_exact h.retract h.section_eq h.complete (fun _ => h.subspace)
    (fun _ => h.quotient) hp

omit [NeZero d] [Nonempty ι] [Nonempty κ] [Nonempty μ] in
theorem PartitionTrace.mean (h : PartitionTrace X Y Z p) :
    ntr X = p * ntr Y + (1-(p:ℂ)) * ntr Z :=
  TraceSplit.mean h ()

lemma PartitionTrace.centred_limit (h : PartitionTrace X Y Z p)
    {b : ℝ} (hb : ntr Z - ntr Y = b)
    (η : Bond d) :
    limit η 1 (centred X) =
      ((1-p) * Real.exp (-p*b) : ℝ) * limit η 1 (centred Z) +
      (p * Real.exp ((1-p)*b) : ℝ) * limit η 1 (centred Y) := by
  have h₁ : Complex.exp (ntr X) = (Real.exp (-p*b) : ℂ) * Complex.exp (ntr Z) := by
    rw [Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_neg,
      ← hb,h.mean]
    congr 1
    ring
  have h₂ : Complex.exp (ntr X) = (Real.exp ((1-p)*b) : ℂ) * Complex.exp (ntr Y) := by
    rw [Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,← hb,h.mean]
    congr 1
    ring
  rw [limit_centred,limit_centred,limit_centred,h.limit_eq,
    mul_add,h₂]
  conv_lhs => rhs; rw [← h₂,h₁]
  push_cast
  ring

omit [NeZero d] in
lemma Exact.mean (h : Exact X Y Z) (hp : (Fintype.card κ : ℝ) = p * Fintype.card ι) :
    ntr X = p * ntr Y + (1-(p:ℂ)) * ntr Z :=
  PartitionTrace.mean (h.partition_trace hp)

lemma Exact.single_eq (h : Exact X Y Z) (hp : (Fintype.card κ : ℝ) = p * Fintype.card ι)
    (η : Bond d) (n : ℕ) :
    single η 1 X n = p * single η 1 Y n + (1-(p:ℂ)) * single η 1 Z n :=
  PartitionTrace.single_eq (h.partition_trace hp) η n

lemma Exact.limit_eq (h : Exact X Y Z) (hp : (Fintype.card κ : ℝ) = p * Fintype.card ι)
    (η : Bond d) :
    limit η 1 X = p * limit η 1 Y + (1-(p:ℂ)) * limit η 1 Z :=
  PartitionTrace.limit_eq (h.partition_trace hp) η

lemma Exact.centred_limit (h : Exact X Y Z)
    (hp : (Fintype.card κ : ℝ) = p * Fintype.card ι) {b : ℝ} (hb : ntr Z - ntr Y = b)
    (η : Bond d) :
    limit η 1 (centred X) =
      ((1-p) * Real.exp (-p*b) : ℝ) * limit η 1 (centred Z) +
      (p * Real.exp ((1-p)*b) : ℝ) * limit η 1 (centred Y) :=
  PartitionTrace.centred_limit (h.partition_trace hp) hb η

end Kpz.ThermalDefect
