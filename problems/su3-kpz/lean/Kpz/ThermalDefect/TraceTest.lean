import Kpz.ThermalDefect.Wire
import Kpz.ThermalDefect.Ratios

/-!
# Identifying register families by traces

Only normalized traces are observed after the register is removed.
A test may add an arbitrary finite spectator and must commute with
all changes of register, including rectangular intertwiners. The
trace identity is closed under limits even if the matrices giving
an initial similarity have no invertible limit.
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


structure TraceTest (B : Type) (d : ℕ) (E : Type) [Fintype E] [DecidableEq E] where
  eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
    (B → Term ι d) → PairM ι E
  continuous : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Continuous (eval (ι:=ι))
  natural : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : B → Term ι d} {D : B → Term κ d} {J : Matrix ι κ ℂ},
    (∀ j, Wire J (A j) (D j)) → Wire J (eval A) (eval D)

def TraceSplit (A : B → Term ι d) (D : B → Term κ d) (H : B → Term μ d) (p : ℝ) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (T : TraceTest B d E),
    ntr (T.eval A) = p * ntr (T.eval D) + (1-(p:ℂ)) * ntr (T.eval H)

variable {A : B → Term ι d} {D : B → Term κ d} {H : B → Term μ d}

omit [NeZero d] in
def TraceTest.atIndex (i : B) : TraceTest B d (Fin d) where
  eval X := X i
  continuous _ := continuous_apply _
  natural h := h i

omit [NeZero d] in
theorem TraceSplit.mean (h : TraceSplit A D H p) (i : B) :
    ntr (A i) = p * ntr (D i) + (1-(p:ℂ)) * ntr (H i) :=
  h (TraceTest.atIndex i)

omit [NeZero d] in
lemma TraceTest.conjugate (T : TraceTest B d E)
    {i : Matrix ι κ ℂ} {j : Matrix κ ι ℂ}
    (hi : i*j = 1) (hj : j*i = 1) (he : ∀ k, Wire i (A k) (D k)) :
    ntr (T.eval A) = ntr (T.eval D) := by
  have eq : Conjugacy (T.eval A) (T.eval D) := {
    i := i ⊗ₖ (1 : Mat E)
    j := j ⊗ₖ (1 : Mat E)
    left := by rw [← mul_kronecker_mul,hi,Matrix.one_mul,one_kronecker_one]
    right := by rw [← mul_kronecker_mul,hj,Matrix.one_mul,one_kronecker_one]
    action := T.natural he }
  have hc := trace_mul_comm i j
  rw [hi,hj,trace_one,trace_one] at hc
  rw [ntr,ntr,eq.trace]
  simp only [Fintype.card_prod,Nat.cast_mul,hc]


omit [NeZero d] in
lemma TraceSplit.of_exact [Nonempty ι] [Nonempty κ] [Nonempty μ]
    {i : Matrix ι κ ℂ} {r : Matrix κ ι ℂ} {q : Matrix μ ι ℂ} {j : Matrix ι μ ℂ}
    (hi : r*i = 1) (hj : q*j = 1) (hc : i*r+j*q = 1)
    (hs : ∀ k, Wire i (A k) (D k)) (ht : ∀ k, Wire q (H k) (A k))
    (hp : (Fintype.card κ:ℝ) = p * Fintype.card ι) :
    TraceSplit A D H p := by
  intro E _ _ T
  have he : Extension (T.eval A) (T.eval D) (T.eval H) := {
    i := i ⊗ₖ (1 : Mat E)
    r := r ⊗ₖ (1 : Mat E)
    p := q ⊗ₖ (1 : Mat E)
    j := j ⊗ₖ (1 : Mat E)
    retract := by rw [← mul_kronecker_mul,hi,Matrix.one_mul,one_kronecker_one]
    section_eq := by rw [← mul_kronecker_mul,hj,Matrix.one_mul,one_kronecker_one]
    complete := by
      rw [← mul_kronecker_mul,← mul_kronecker_mul,← add_kronecker,hc,Matrix.one_mul,
        one_kronecker_one]
    subspace := T.natural hs
    quotient := (T.natural ht).symm }
  have hd : (Fintype.card ι:ℂ) = Fintype.card κ + Fintype.card μ := by
    have e := congrArg Matrix.trace hc
    rwa [trace_add,trace_mul_comm i,trace_mul_comm j,hi,hj,trace_one,trace_one,trace_one,
      eq_comm] at e
  have h₁ : (Fintype.card κ:ℂ) = (p:ℂ) * Fintype.card ι := by exact_mod_cast hp
  have h₂ : (Fintype.card μ:ℂ) = (1-(p:ℂ)) * Fintype.card ι := by
    rw [sub_mul,one_mul,← h₁,hd,add_sub_cancel_left]
  have ha : (Fintype.card ι:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : (Fintype.card κ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz : (Fintype.card μ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ntr,ntr,ntr,he.trace]
  simp only [Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev]
  rw [(eq_div_iff ha).mpr h₂.symm, (eq_div_iff ha).mpr h₁.symm]
  field_simp

omit [NeZero d] in
/-- Conjugate tuples may tend to different limits. Either limit can
be used in a trace identity. -/
theorem TraceSplit.of_limit {α : Type} {l : Filter α} [l.NeBot]
    {ν : Type} [Fintype ν] [DecidableEq ν]
    {A' : B → Term ν d} (h : TraceSplit A' D H p)
    (X : α → B → Term ι d) (Y : α → B → Term ν d)
    (hx : Tendsto X l (𝓝 A)) (hy : Tendsto Y l (𝓝 A'))
    (hc : ∀ᶠ r in l, ∃ i : Matrix ι ν ℂ, ∃ j : Matrix ν ι ℂ,
      i*j = 1 ∧ j*i = 1 ∧ ∀ b, Wire i (X r b) (Y r b)) :
    TraceSplit A D H p := by
  intro E _ _ T
  refine Eq.trans ?_ (h T)
  have hn (β : Type) [Fintype β] : Continuous (ntr (ι:=β)) := by
    unfold ntr Matrix.trace
    fun_prop
  refine tendsto_nhds_unique
    (((hn _).comp (T.continuous ι)).continuousAt.tendsto.comp hx)
    ((((hn _).comp (T.continuous ν)).continuousAt.tendsto.comp hy).congr' ?_)
  filter_upwards [hc] with r hr
  obtain ⟨i,j,hi,hj,he⟩ := hr
  exact (T.conjugate hi hj he).symm

end Kpz.ThermalDefect
