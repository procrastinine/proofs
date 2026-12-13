module

public import Quench.FK.QuantumSigns

/-!
# A ferromagnetic quantum Potts model on an arbitrary finite network

We allow loops and repeated edges, and independent nonnegative
couplings on all sites and edges. A quadratic addition to each
single-site transition rate allows sites with zero field to be treated
by the same positive mesh. It vanishes in the generator.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts Matrix Filter Topology NormedSpace

variable {J E C : Type*}

structure Network (J E : Type*) where
  ends : E → J × J
  exchange : E → ℝ
  field : J → ℝ
  exchange_nonneg : ∀ e, 0 ≤ exchange e
  field_nonneg : ∀ j, 0 ≤ field j

namespace Network

variable (P : Network J E)

def uniform (s : Equiv.Perm J) : Network J J where
  ends j := (j,s j)
  exchange _ := 1
  field _ := 1
  exchange_nonneg _ := zero_le_one
  field_nonneg _ := zero_le_one

variable [Fintype J] [DecidableEq J] [Fintype E] (C : Type*) [Fintype C] [DecidableEq C]

/-- The physical Hamiltonian, with both elementary terms traceless for
distinct endpoints of the spatial bonds. -/
def H : Matrix (J → C) (J → C) ℝ :=
  -((∑ e, P.exchange e • spatial C (P.ends e)) + ∑ j, P.field j • transverse C j)

def shift := (∑ e, P.exchange e) + ∑ j, P.field j

def raw : Matrix (J → C) (J → C) ℝ :=
  (∑ e, P.exchange e • (spatial C (P.ends e) + 1)) + ∑ j, P.field j • recolour j

theorem raw_eq : P.raw C = P.shift • (1 : Matrix (J → C) (J → C) ℝ) - P.H C := by
  simp only [raw, H, shift, transverse, smul_add, smul_sub, sum_add_distrib,
    sum_sub_distrib, add_smul, Finset.sum_smul]
  abel

theorem uniform_H (s : Equiv.Perm J) : (uniform s).H C = Potts.H s := by
  simp only [H, uniform, one_smul, hamiltonian, sum_add_distrib]

variable {C}

omit [DecidableEq J] in
private theorem exchange_entry (a b : J → C) (p : J × J) :
    (spatial C p + 1) b a = δ b a * (q C * δ (a p.1) (a p.2)) := by
  simp only [spatial, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : b = a
  · subst b
    simp
  · simp [δ, h]

theorem raw_apply (a b : J → C) :
    P.raw C b a =
      (∑ j, P.field j * recolour j b a) +
      δ b a * ∑ e, P.exchange e * (q C * δ (a (P.ends e).1) (a (P.ends e).2)) := by
  rw [raw, Matrix.add_apply, add_comm]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, exchange_entry, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun e _ => mul_left_comm _ _ _)

/-- Positive vertical normalization, even if the original field vanishes. -/
def jump (d : ℝ) (j : J) := d * (P.field j + d)

omit [Fintype J] [DecidableEq J] [Fintype E] in
theorem jump_pos {d : ℝ} (hd : 0 < d) (j : J) : 0 < P.jump d j :=
  mul_pos hd (add_pos_of_nonneg_of_pos (P.field_nonneg j) hd)

def kernel (C : Type*) [Fintype C] [DecidableEq C] (d : ℝ) :
    Matrix (J → C) (J → C) ℝ :=
  fun b a => (∏ j, (δ (a j) (b j) + P.jump d j)) *
    ∏ e, (1 + d * (P.exchange e * (q C * δ (a (P.ends e).1) (a (P.ends e).2))))

omit [DecidableEq J] in
theorem kernel_zero : P.kernel C 0 = 1 := by
  ext b a
  simp only [kernel, jump, zero_mul, add_zero, prod_const_one, mul_one, prod_delta,
    Matrix.one_apply]
  rfl

omit [Fintype J] [DecidableEq J] [Fintype E] in
private theorem jump_deriv (j : J) (c : ℝ) :
    HasDerivAt (fun d => c + P.jump d j) (P.field j) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa [jump] using (h.fun_mul (h.const_add (P.field j))).const_add c

theorem kernel_deriv (b a : J → C) :
    HasDerivAt (fun d => P.kernel C d b a) (P.raw C b a) 0 := by
  have hv := HasDerivAt.fun_finsetProd (u := univ)
    (fun j _ => P.jump_deriv j (δ (a j) (b j)))
  have he := HasDerivAt.fun_finsetProd (u := univ)
    (fun e _ => ((hasDerivAt_id' (0 : ℝ)).mul_const
      (P.exchange e * (q C * δ (a (P.ends e).1) (a (P.ends e).2)))).const_add 1)
  have h := hv.fun_mul he
  rw [P.raw_apply]
  simpa only [kernel, jump, zero_mul, add_zero, prod_const_one, mul_one, one_mul,
    smul_eq_mul, prod_delta, recolour, mul_comm (P.field _)] using h


/-- The same sequence treats an interval of length zero by shrinking
its time layer faster than the ordinary mesh size. -/
def step (t : ℝ) (n : ℕ) : ℝ :=
  (1 / (n+1 : ℕ)) * (t + 1 / (n+1 : ℕ))

theorem step_pos {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 < step t n := by
  unfold step
  positivity

variable [Nonempty C]

theorem kernel_limit (t : ℝ) :
    Tendsto (fun n => P.kernel C (step t n) ^ (n+1)) atTop
      (𝓝 (exp (t • P.raw C))) := by
  let k := fun d : ℝ => P.kernel C (d * (t+d))
  have hk : k 0 = 1 := by simp [k, kernel_zero]
  have hd (a b : J → C) : HasDerivAt (fun d => k d a b) ((t • P.raw C) a b) 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    have ht : HasDerivAt (fun d => d * (t+d)) t 0 := by
      simpa using h.fun_mul (h.const_add t)
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    exact HasDerivAt.comp 0 (by simpa only [zero_mul] using P.kernel_deriv a b) ht
  have h := Heat.matrix_limit hk hd 1
  rw [one_smul] at h
  exact (tendsto_add_atTop_iff_nat 1).mpr h

def heat (C : Type*) [Fintype C] [DecidableEq C] (E₀ t : ℝ) : Matrix (J → C) (J → C) ℝ :=
  exp (t • (E₀ • (1 : Matrix (J → C) (J → C) ℝ) - P.H C))

theorem heat_eq (E₀ t : ℝ) : P.heat C E₀ t =
    Real.exp (t * (E₀ - P.shift)) • exp (t • P.raw C) := by
  have he : t • (E₀ • (1 : Matrix (J → C) (J → C) ℝ) - P.H C) =
      (t * (E₀ - P.shift)) • (1 : Matrix (J → C) (J → C) ℝ) + t • P.raw C := by
    rw [P.raw_eq, ← smul_smul, ← smul_add, sub_smul, sub_add_sub_cancel]
  rw [heat, he, Heat.add_identity]

omit [Nonempty C] in
theorem uniform_heat (s : Equiv.Perm J) (E₀ t : ℝ) :
    (uniform s).heat C E₀ t = Potts.heat (C := C) s E₀ t := by
  rw [heat, uniform_H, Potts.heat]

end Network

end Quench.FK
