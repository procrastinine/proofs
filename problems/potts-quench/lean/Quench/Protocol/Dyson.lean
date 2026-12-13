module

public import Quench.Protocol.Comparison
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Ordered imaginary-time expansions

Each term integrates a labelled word over a simplex. We extend the
word by zero outside the open simplex, so that no convention at
coincident marks affects the series. The same formalism applies to
differences of systems. The only growth assumption here is integrable
domination at each order with a summable tail at every field strength.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

abbrev Angles (m : ℕ) := Fin m → ℝ
abbrev Marks (α : Type*) := ∀ n : ℕ, (Fin n → α) → Angles n → ℂ
abbrev Profile (α : Type*) := ℝ → α → ℂ
abbrev Majorant := ∀ n : ℕ, Angles n → ℝ

def Ordered {n : ℕ} (x : Angles n) := StrictMono x ∧ ∀ j, x j ∈ Ioo 0 1

variable {α ι : Type*} {l : Filter ι} {W : ι → Marks α} {U : Majorant}
    {K : Marks α} {c : Profile α} {R : ℝ}

def Words (l : Filter ι) (W : ι → Marks α) :=
  ∀ n a x, Ordered x → Tendsto (fun i => W i n a x) l (𝓝 0)

structure Dominated (W : ι → Marks α) (U : Majorant) : Prop where
  support : ∀ i n a x, ¬Ordered x → W i n a x = 0
  meas : ∀ i n a, Measurable (W i n a)
  bound : ∀ i n a x, ‖W i n a x‖ ≤ U n x
  nonneg : ∀ n x, 0 ≤ U n x
  integrable : ∀ n, Integrable (U n)
  tail : ∀ R : ℝ, 0 ≤ R → Summable (fun n => (∫ x, U n x) * R ^ n)

structure Controlled (K : Marks α) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  meas : ∀ n a, Measurable (K n a)
  bound : ∀ n a x, ‖K n a x‖ ≤ R ^ n

structure BoundedField (c : Profile α) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  meas : ∀ a, Measurable (fun x => c x a)
  bound : ∀ x a, ‖c x a‖ ≤ R

/-- The imaginary-time field includes the expansion sign. Thus the
unit on pulse probes the generator with one field subtracted. -/
def insertions (c : Profile α) : Marks α :=
  fun _ a x => ∏ j, c (x j) (a j)

theorem BoundedField.controlled (h : BoundedField c R) : Controlled (insertions c) R where
  nonneg := h.nonneg
  meas n a := Finset.measurable_prod _ (fun j _ => (h.meas _).comp (measurable_pi_apply j))
  bound n a x := by
    rw [insertions,norm_prod]
    calc
      _ ≤ ∏ _j : Fin n, R := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h.bound _ _)
      _ = _ := by simp

theorem Dominated.int (h : Dominated W U) (i : ι) (n : ℕ) (a : Fin n → α) :
    Integrable (W i n a) :=
  (h.integrable n).mono' (h.meas i n a).aestronglyMeasurable (.of_forall (h.bound i n a))

theorem Dominated.mul_bound (h : Dominated W U) (hk : Controlled K R)
    (i : ι) (n : ℕ) (a : Fin n → α) (x : Angles n) :
    ‖W i n a x * K n a x‖ ≤ U n x * R ^ n := by
  rw [norm_mul]
  exact mul_le_mul (h.bound i n a x) (hk.bound n a x) (norm_nonneg _) (h.nonneg _ _)

theorem Dominated.mul_int (h : Dominated W U) (hk : Controlled K R)
    (i : ι) (n : ℕ) (a : Fin n → α) :
    Integrable (fun x => W i n a x * K n a x) :=
  ((h.integrable n).mul_const _).mono' ((h.meas i n a).mul (hk.meas n a)).aestronglyMeasurable
    (.of_forall (h.mul_bound hk i n a))

variable [Fintype α]

def orderTerm (V K : Marks α) (n : ℕ) : ℂ :=
  ∑ a : Fin n → α, ∫ x, V n a x * K n a x

def pairing (V K : Marks α) : ℂ := ∑' n, orderTerm V K n

def partition (V : Marks α) (c : Profile α) : ℂ := pairing V (insertions c)

theorem Dominated.order_bound (h : Dominated W U) (hk : Controlled K R)
    (i : ι) (n : ℕ) :
    ‖orderTerm (W i) K n‖ ≤ (∫ x, U n x) * ((Fintype.card α : ℝ) * R) ^ n := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a : Fin n → α, ∫ x, U n x * R ^ n :=
      Finset.sum_le_sum (fun a _ => norm_integral_le_of_norm_le
        ((h.integrable n).mul_const _) (.of_forall (h.mul_bound hk i n a)))
    _ = _ := by
      rw [integral_mul_const,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,mul_pow]
      ring

theorem Dominated.summable (h : Dominated W U) (hk : Controlled K R) (i : ι) :
    Summable (orderTerm (W i) K) :=
  (h.tail _ (mul_nonneg (Nat.cast_nonneg _) hk.nonneg)).of_norm_bounded (h.order_bound hk i)

theorem Dominated.pairing_bound (h : Dominated W U) (hk : Controlled K R) (i : ι) :
    ‖pairing (W i) K‖ ≤ ∑' n, (∫ x, U n x) * ((Fintype.card α : ℝ) * R) ^ n :=
  (norm_tsum_le_tsum_norm (h.summable hk i).norm).trans
    ((h.summable hk i).norm.tsum_le_tsum (h.order_bound hk i)
      (h.tail _ (mul_nonneg (Nat.cast_nonneg _) hk.nonneg)))

theorem Words.pairing [l.IsCountablyGenerated] (hw : Words l W)
    (h : Dominated W U) (hk : Controlled K R) :
    Tendsto (fun i => pairing (W i) K) l (𝓝 0) := by
  have ht : ∀ n a, Tendsto (fun i => ∫ x, W i n a x * K n a x) l (𝓝 0) := by
    intro n a
    rw [← integral_zero (α := Angles n) (G := ℂ) (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => U n x * R ^ n)
      (.of_forall fun i => (h.mul_int hk i n a).aestronglyMeasurable)
      (.of_forall fun i => .of_forall (h.mul_bound hk i n a)) ((h.integrable n).mul_const _)
      (.of_forall fun x => ?_)
    by_cases ho : Ordered x
    · simpa using (hw n a x ho).mul_const (K n a x)
    simp only [h.support _ _ _ _ ho,zero_mul]
    exact tendsto_const_nhds
  have hs : ∀ n, Tendsto (fun i => orderTerm (W i) K n) l (𝓝 0) := by
    intro n
    simpa [orderTerm] using tendsto_finsetSum Finset.univ (fun a _ => ht n a)
  simpa [Quench.Protocol.pairing] using tendsto_tsum_of_dominated_convergence
    (f := fun i n => orderTerm (W i) K n) (g := fun _ => 0)
    (h.tail _ (mul_nonneg (Nat.cast_nonneg (Fintype.card α)) hk.nonneg)) hs
    (.of_forall (h.order_bound hk))

theorem Words.partition [l.IsCountablyGenerated] (hw : Words l W)
    (h : Dominated W U) (hc : BoundedField c R) :
    Tendsto (fun i => partition (W i) c) l (𝓝 0) :=
  hw.pairing h hc.controlled

end Quench.Protocol
end
