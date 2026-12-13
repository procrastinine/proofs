import Kpz.Profile.ScatterGaugeChainWeights
import Kpz.Profile.ScatterGaugeTrial

/-!
# Spatial and relative-rotation tests from the same cuts

Before and after a cell the boundary observables differ by just its
spin. Summing such differences with two real modulations gives the
complex packet. For the relative rotation we use the difference of
the two means of the initial boundaries.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Real
open scoped Matrix.Norms.L2Operator ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}

def test (R : ℝ) (t : Bool) (u : Fin j → ℝ) (x : Boundary j) :=
  if x.1 = t then (if x.2.1 then -u x.2.2 else u x.2.2) / R else 0

def turnTest (R : ℝ) (x : Boundary j) :=
  if x.2.1 then 0 else (if x.1 then R else -R) / (j:ℝ)

theorem test_centered (R : ℝ) (t : Bool) (u : Fin j → ℝ) :
    ∑ x, test R t u x = 0 := by
  cases t <;> simp [Fintype.sum_prod_type,test,neg_div]

theorem turn_centered (R : ℝ) : ∑ x : Boundary j, turnTest R x = 0 := by
  simp [Fintype.sum_prod_type,turnTest,neg_div]

variable [NeZero j] (b : α → Bool) (t : Bool) (u : Fin j → ℝ)
  (X Y : Index α β j → Matrix (Fin d) (Fin d) ℂ)

lemma test_mix :
    (cuts β j b).evaluate (test R t u) X Y =
      ∑ i : Fin j × β, u i.1 • R⁻¹ • (if t then Y else X) (Sum.inl i) := by
  let Z := if t then Y else X
  have he : (cuts β j b).evaluate (test R t u) X Y =
      ∑ i : Fin j, ((-u i/R) • ((tail β j b t (i.val+1)).map Z).sum +
        (u i/R) • ((tail β j b t i).map Z).sum) := by
    cases t <;> simp [Z,Cuts.evaluate,mix,cuts,test,position,Fintype.sum_prod_type,
      Finset.sum_add_distrib]
  rw [he,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_div,neg_smul,add_comm,←sub_eq_add_neg,←smul_sub,block_sum b t Z i,div_eq_mul_inv,mul_smul,
    Finset.smul_sum,Finset.smul_sum]

lemma turn_mix_eq :
    (cuts β j b).evaluate (turnTest R) X Y =
      R • (mix (reference β j b true) Y - mix (reference β j b false) X) := by
  rw [reference_mix,reference_mix,smul_sub]
  simp only [Cuts.evaluate,mix,cuts,turnTest,position,Fintype.sum_prod_type,
    Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,zero_smul,Finset.sum_const_zero,
    zero_add,add_zero,neg_smul,div_eq_mul_inv,mul_smul,Finset.smul_sum,sub_eq_add_neg,
    Finset.sum_neg_distrib]

variable {b} {l : Index α β j → RowLabel}
  (h : Small l (Sum.inl : Fin j × β → Index α β j) R K ε)
  {u v : Fin j → ℝ} (hu : ∀ i, |u i| ≤ K) (hv : ∀ i, |v i| ≤ K)

def observation (b : α → Bool) (t : Bool) (h : Small l (Sum.inl : Fin j × β → Index α β j) R K ε)
    (hu : ∀ i, |u i| ≤ K) (hv : ∀ i, |v i| ≤ K) :
    Observation (Fin j × β) l R K (word β j b t) where
  g := Sum.inl
  w := reference β j b t
  ε := ε
  cut := reference_cut b t
  size := h
  cosine x := u x.1
  sine x := v x.1
  re_le x := hu x.1
  im_le x := hv x.1

def tests (d : ℕ) [NeZero d] (b : α → Bool)
    (h : Small l (Sum.inl : Fin j × β → Index α β j) R K ε)
    (hu : ∀ i, |u i| ≤ K) (hv : ∀ i, |v i| ≤ K) :
    Tests d (observation b false h hu hv) (observation b true h hu hv) (cuts β j b) where
  f := test R false u
  f' := test R false v
  g := test R true u
  g' := test R true v
  r := turnTest R
  left := ⟨test_centered _ _ _,test_mix b false u⟩
  left' := ⟨test_centered _ _ _,test_mix b false v⟩
  right := ⟨test_centered _ _ _,test_mix b true u⟩
  right' := ⟨test_centered _ _ _,test_mix b true v⟩
  rotate := ⟨turn_centered _,turn_mix_eq b⟩

end Kpz.Profile.Gauge.Chain
