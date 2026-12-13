import Gacs.SiteResponse

/-!
# A signed product expansion of a spin circuit

Take the vector spaces of one spin and of a whole array over the reals.
For example, these can be Hermitian operators and `pack` can be the tensor
product. Each step is a product map plus a signed multiple of a product
map differing only on its support. Read all spins by a product functional.
The reference scalar must be strictly positive on each individual spin.
-/

open Finset Real

noncomputable section

namespace Gacs.LocalWeights

variable {X E W : Type*} [DecidableEq X] [AddCommGroup W] [Module ℝ W]
  {P : Footprints ℕ X} {a : ℕ → ℝ}

/-- Only the global time step has to be linear in this statement.
The scalar size can be the trace norm. -/
structure ArrayCircuit (P : Footprints ℕ X) (a : ℕ → ℝ) (E W : Type*)
    [AddCommGroup W] [Module ℝ W] where
  pack : (X → E) → W
  initial : X → E
  step : ℕ → W →ₗ[ℝ] W
  ideal : ℕ → X → E → E
  change : ℕ → X → E → E
  rule : ∀ i v, step i (pack v) =
    pack (fun x => ideal i x (v x)) + a i • pack (fun x => change i x (v x))
  outside : ∀ i x, x ∉ P.F i → change i x = ideal i x
  size : E → ℝ
  K : ℝ
  initial_size : ∀ x, size (initial x) ≤ K
  ideal_size : ∀ i x v, size (ideal i x v) ≤ size v
  change_size : ∀ i x v, size (change i x v) ≤ size v

namespace ArrayCircuit

variable (c : ArrayCircuit P a E W)

def run : ℕ → W
  | 0 => c.pack c.initial
  | i+1 => c.step i (run i)

def line (x : X) (A : Finset ℕ) : ℕ → E
  | 0 => c.initial x
  | i+1 =>
    if i ∈ A then c.change i x (line x A i)
    else c.ideal i x (line x A i)

theorem line_bound (x : X) (A : Finset ℕ) (n : ℕ) : c.size (c.line x A n) ≤ c.K := by
  induction n with
  | zero => exact c.initial_size x
  | succ i ih =>
    rw [line]
    split
    · exact (c.change_size i x _).trans ih
    · exact (c.ideal_size i x _).trans ih

theorem line_ignore (x : X) (A B : Finset ℕ) (n : ℕ)
    (h : ∀ i ∈ B, x ∉ P.F i) :
    c.line x (A ∪ B) n = c.line x A n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [line, line, ih]
    by_cases hi : i ∈ B
    · simp [c.outside i x (h i hi)]
    · simp [hi]

theorem late (x : X) (A : Finset ℕ) (n i : ℕ) (h : n ≤ i) :
    c.line x (insert i A) n = c.line x A n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [line, line, ih (by omega)]
    simp [show j ≠ i by omega]

theorem expansion (n : ℕ) :
    c.run n = ∑ A ∈ (range n).powerset,
      (∏ i ∈ A, a i) • c.pack (fun x => c.line x A n) := by
  induction n with
  | zero => simp [run, line]
  | succ i ih =>
    rw [run, ih, map_sum, range_add_one, sum_powerset_insert (notMem_range_self),
      ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro A hA
    have hi : i ∉ A := fun h => notMem_range_self (mem_powerset.mp hA h)
    rw [map_smul, c.rule, smul_add, smul_smul, prod_insert hi, mul_comm (a i)]
    simp [line, hi, c.late]

variable [Fintype X]

/-- Bounds on the individual end effects, including their reference
values on the unperturbed circuit. -/
structure Read (n : ℕ) where
  globalRead : W →ₗ[ℝ] ℝ
  effect : X → E → ℝ
  tensor : ∀ v, globalRead (c.pack v) = ∏ x, effect x (v x)
  p : ℝ
  p_pos : 0 < p
  margin : ∀ x, p ≤ effect x (c.line x ∅ n)
  M : ℝ
  one : 1 ≤ M
  bound : ∀ x v, c.size v ≤ c.K → |effect x v| ≤ M * p
  cost : ∀ i, |a i| * M ^ (P.F i).card ≤ P.b i

namespace Read

variable {c} {n : ℕ} (d : c.Read n)

def ref (x : X) := d.effect x (c.line x ∅ n)

theorem ref_pos (x : X) : 0 < d.ref x := d.p_pos.trans_le (d.margin x)

def response : Response P a where
  q x A := d.effect x (c.line x A n) / d.ref x
  M := d.M
  unit x := div_self (d.ref_pos x).ne'
  ignore x A B h := by rw [c.line_ignore x A B n h]
  one := d.one
  cost_one x A := by
    apply Response.uniform d.one
    · rw [abs_div, abs_of_pos (d.ref_pos x), div_le_iff₀ (d.ref_pos x)]
      exact (d.bound x _ (c.line_bound x A n)).trans
        (mul_le_mul_of_nonneg_left (d.margin x) (le_trans zero_le_one d.one))
    · intro h
      have he : c.line x A n = c.line x ∅ n := by simpa using c.line_ignore x ∅ A n h
      rw [he]
      exact div_self (d.ref_pos x).ne'
  cost := d.cost

theorem value :
    d.globalRead (c.run n) = (∏ x, d.ref x) * Z d.response.weight (range n) := by
  rw [c.expansion, map_sum, Z_eq, mul_sum]
  refine sum_congr rfl ?_
  intro A _
  have h : 0 < ∏ x, d.ref x := prod_pos fun x _ => d.ref_pos x
  simp only [map_smul, smul_eq_mul, d.tensor, Response.weight, response, prod_div_distrib]
  field_simp

/-- Positivity of a global read follows from one-spin bounds. -/
theorem positive : 0 < d.globalRead (c.run n) := by
  rw [d.value]
  exact mul_pos (prod_pos fun x _ => d.ref_pos x) (d.response.positive _)

theorem change_one (e : c.Read n) {x : X} (h : ∀ y, y ≠ x → d.effect y = e.effect y) :
    d.globalRead (c.run n) * e.ref x ≤
      exp (4 * P.δ) * (e.globalRead (c.run n) * d.ref x) := by
  have he : ∀ y, y ≠ x → d.response.q y = e.response.q y := by
    intro y hy
    simp [response, ref, h y hy]
  have hz := d.response.one_change e.response he (range n)
  have hprod : (∏ y ∈ univ.erase x, d.ref y) = ∏ y ∈ univ.erase x, e.ref y := by
    exact prod_congr rfl fun y hy => by rw [ref, ref, h y (mem_erase.mp hy).1]
  rw [d.value, e.value, ← mul_prod_erase univ _ (mem_univ x),
    ← mul_prod_erase univ e.ref (mem_univ x), hprod]
  have hp := prod_pos (s := univ.erase x) (fun y _ => e.ref_pos y)
  have hx := mul_nonneg (mul_pos (d.ref_pos x) (e.ref_pos x)).le hp.le
  convert mul_le_mul_of_nonneg_left hz hx using 1 <;> ring

end Read
end ArrayCircuit
end Gacs.LocalWeights
