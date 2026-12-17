import Kpz.ThermalDefect.Lift

/-!
# The dimension factors and the trace subtraction at fusion

We use the normalized trace on each register. The relative dimensions give
the two coefficients. Subtracting the scalar separately on each summand
accounts for the two exponential factors.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}


omit [NeZero d] in
lemma BasisChange.card (h : BasisChange X Y) :
    (Fintype.card ι : ℂ) = Fintype.card κ := by
  have he := trace_mul_comm h.i h.j
  rwa [h.left,h.right,trace_one,trace_one] at he

omit [NeZero d] in
lemma Exact.card (h : Exact X Y Z) :
    (Fintype.card ι : ℂ) = Fintype.card κ + (Fintype.card μ : ℂ) := by
  have he := congrArg Matrix.trace h.complete
  rw [trace_add,trace_mul_comm h.i,trace_mul_comm h.j,h.retract,h.section_eq,
    trace_one,trace_one,trace_one] at he
  exact he.symm

omit [NeZero d] in
lemma Exact.trace (h : Exact X Y Z) : X.trace = Y.trace + Z.trace := by
  refine (show Extension X Y Z from ?_).trace
  exact {
    i := h.i ⊗ₖ (1 : One d)
    r := h.r ⊗ₖ (1 : One d)
    p := h.p ⊗ₖ (1 : One d)
    j := h.j ⊗ₖ (1 : One d)
    retract := by rw [← mul_kronecker_mul,h.retract,Matrix.one_mul,one_kronecker_one]
    section_eq := by rw [← mul_kronecker_mul,h.section_eq,Matrix.one_mul,one_kronecker_one]
    complete := by
      rw [← mul_kronecker_mul,← mul_kronecker_mul,← add_kronecker,h.complete,Matrix.one_mul,
        one_kronecker_one]
    subspace := h.subspace
    quotient := h.quotient.symm }

lemma free_partition (η : Bond d) (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    partition (free η ι n) 1 = (Fintype.card ι : ℂ) * partition (η.HZ 0 (n+1)) 1 := by
  rw [partition,free,weight_siteHom,siteHom_apply,trace_kronecker,trace_one,partition]

lemma BasisChange.single_eq (h : BasisChange X Y) (η : Bond d) (n : ℕ) :
    single η 1 X n = single η 1 Y n := by
  change partition (inserted η X n) 1 / partition (free η ι n) 1 =
    partition (inserted η Y n) 1 / partition (free η κ n) 1
  rw [(h.lift η n).partition_eq,free_partition,free_partition,h.card]

variable [Nonempty ι] [Nonempty κ] [Nonempty μ] {p : ℝ}

omit [Nonempty ι] [Nonempty κ] in
lemma BasisChange.limit_eq (h : BasisChange X Y) (η : Bond d) :
    limit η 1 X = limit η 1 Y := by
  unfold limit
  rw [funext (h.single_eq η)]

omit [NeZero d] [Nonempty κ] [Nonempty μ] in
lemma Exact.proportions (h : Exact X Y Z)
    (hp : (Fintype.card κ : ℝ) = p * Fintype.card ι) :
    (p:ℂ) = Fintype.card κ / (Fintype.card ι:ℂ) ∧
    (1-(p:ℂ)) = Fintype.card μ / (Fintype.card ι:ℂ) := by
  have hn : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (Fintype.card κ:ℂ) = (p:ℂ) * Fintype.card ι := by exact_mod_cast hp
  refine ⟨(eq_div_iff hn).mpr he.symm,(eq_div_iff hn).mpr ?_⟩
  rw [sub_mul,one_mul,← he,h.card,add_sub_cancel_left]

def centred {d : ℕ} (X : Term ι d) := X - ntr X • 1

omit [Nonempty ι] in
lemma centred_shift (η : Bond d) (X : Term ι d) (n : ℕ) :
    single η 1 (centred X) n = Complex.exp (ntr X) * single η 1 X n := by
  rw [single,single,value,value,centred,map_sub,map_smul,map_one,← add_sub_assoc,
    partition,Periodic.scalar_weight,trace_smul,smul_eq_mul,mul_div_assoc]
  rfl

lemma limit_centred (η : Bond d) (X : Term ι d) :
    limit η 1 (centred X) = Complex.exp (ntr X) * limit η 1 X := by
  refine tendsto_nhds_unique (single_limit η 1 (centred X)) ?_
  rw [funext (centred_shift η X)]
  exact (single_limit η 1 X).const_mul _

end Kpz.ThermalDefect
