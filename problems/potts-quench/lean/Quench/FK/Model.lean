module

public import Quench.FK.Wire
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The finite random-cluster law

We put a separate nonnegative edge odds on each member of a finite edge
set. The cluster weight is a real number at least one. Observables may
depend on the full open configuration, even when a connectivity test can
use the boundary partition.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*}

structure Model (V E : Type*) where
  q : ℝ
  one_le : 1 ≤ q
  ends : E → V × V
  odds : E → ℝ
  nonneg : ∀ e, 0 ≤ odds e

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

theorem q_pos : 0 < P.q := one_pos.trans_le P.one_le

theorem qm_nonneg : 0 ≤ P.q - 1 := sub_nonneg.mpr P.one_le

def openProd (ω : Finset E) := ∏ e ∈ ω, P.odds e

def weight (ω : Finset E) := P.openProd ω * P.q ^ components (r ⊔ links P.ends ω)

def total (f : Finset E → ℝ) : ℝ := ∑ ω ∈ T.powerset, P.weight r ω * f ω

def Z : ℝ := P.total r T (fun _ => 1)

def mean (f : Finset E → ℝ) : ℝ := P.total r T f / P.Z r T

def cov (f g : Finset E → ℝ) : ℝ :=
  P.mean r T (fun ω => f ω * g ω) - P.mean r T f * P.mean r T g

def connect (a : V × V) (ω : Finset E) : ℝ := linked (r ⊔ links P.ends ω) a

def prob (a : V × V) : ℝ := P.mean r T (P.connect r a)

theorem weight_nonneg (ω : Finset E) : 0 ≤ P.weight r ω :=
  mul_nonneg (Finset.prod_nonneg fun e _ => P.nonneg e) (pow_nonneg P.q_pos.le _)

@[simp] theorem weight_empty : P.weight r ∅ = P.q ^ components r := by
  simp [weight, openProd]

@[simp] theorem Z_empty : P.Z r ∅ = P.q ^ components r := by simp [Z, total]

theorem Z_sum : P.Z r T = ∑ ω ∈ T.powerset, P.weight r ω := by simp [Z, total]

theorem Z_pos : 0 < P.Z r T := by
  rw [Z_sum]
  refine sum_pos' (fun ω _ => P.weight_nonneg r ω)
    ⟨∅, mem_powerset.mpr (empty_subset T), ?_⟩
  rw [weight_empty]
  exact pow_pos P.q_pos _

theorem Z_mean (f : Finset E → ℝ) :
    P.Z r T * P.mean r T f = P.total r T f :=
  mul_div_cancel₀ _ (P.Z_pos r T).ne'

theorem mean_empty (f : Finset E → ℝ) : P.mean r ∅ f = f ∅ := by
  rw [mean, Z_empty]
  simp [total, mul_div_cancel_left₀ _ (pow_ne_zero _ P.q_pos.ne')]

theorem total_add (f g : Finset E → ℝ) :
    P.total r T (fun ω => f ω + g ω) = P.total r T f + P.total r T g := by
  simp [total, mul_add, sum_add_distrib]

theorem total_sub (f g : Finset E → ℝ) :
    P.total r T (fun ω => f ω - g ω) = P.total r T f - P.total r T g := by
  simp [total, mul_sub, sum_sub_distrib]

theorem total_mul (c : ℝ) (f : Finset E → ℝ) :
    P.total r T (fun ω => c * f ω) = c * P.total r T f := by
  simp only [total, mul_sum, mul_left_comm c]

theorem total_const (c : ℝ) : P.total r T (fun _ => c) = P.Z r T * c := by
  simp only [total, Z_sum, sum_mul]

theorem mean_const (c : ℝ) : P.mean r T (fun _ => c) = c := by
  rw [mean, total_const, mul_div_cancel_left₀ _ (P.Z_pos r T).ne']

theorem mean_add (f g : Finset E → ℝ) :
    P.mean r T (fun ω => f ω + g ω) = P.mean r T f + P.mean r T g := by
  rw [mean, total_add, add_div, mean, mean]

theorem mean_sub (f g : Finset E → ℝ) :
    P.mean r T (fun ω => f ω - g ω) = P.mean r T f - P.mean r T g := by
  rw [mean, total_sub, sub_div, mean, mean]

theorem mean_mul (c : ℝ) (f : Finset E → ℝ) :
    P.mean r T (fun ω => c * f ω) = c * P.mean r T f := by
  rw [mean, total_mul, mul_div_assoc, mean]

theorem mean_mul_right (c : ℝ) (f : Finset E → ℝ) :
    P.mean r T (fun ω => f ω * c) = P.mean r T f * c := by
  simp only [mul_comm _ c, mean_mul]

theorem mean_mono {f g : Finset E → ℝ} (h : ∀ ω ⊆ T, f ω ≤ g ω) :
    P.mean r T f ≤ P.mean r T g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left
    (h ω (mem_powerset.mp hω)) (P.weight_nonneg r ω))) (P.Z_pos r T).le

theorem mean_congr {f g : Finset E → ℝ} (h : ∀ ω ⊆ T, f ω = g ω) :
    P.mean r T f = P.mean r T g :=
  le_antisymm (P.mean_mono r T fun ω hω => (h ω hω).le)
    (P.mean_mono r T fun ω hω => (h ω hω).ge)

theorem mean_nonneg {f : Finset E → ℝ} (h : ∀ ω ⊆ T, 0 ≤ f ω) :
    0 ≤ P.mean r T f :=
  (P.mean_const r T 0).symm.le.trans (P.mean_mono r T h)

theorem mean_le {f : Finset E → ℝ} {c : ℝ} (h : ∀ ω ⊆ T, f ω ≤ c) :
    P.mean r T f ≤ c :=
  (P.mean_mono r T h).trans (P.mean_const r T c).le

theorem mean_abs {f : Finset E → ℝ} {c : ℝ} (h : ∀ ω ⊆ T, |f ω| ≤ c) :
    |P.mean r T f| ≤ c := by
  refine abs_le.mpr ⟨?_, P.mean_le r T fun ω hω => (abs_le.mp (h ω hω)).2⟩
  exact (P.mean_const r T (-c)).symm.le.trans
    (P.mean_mono r T fun ω hω => (abs_le.mp (h ω hω)).1)

theorem prob_mem (a : V × V) : P.prob r T a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.mean_nonneg r T fun _ _ => (linked_mem _ _).1,
    P.mean_le r T fun _ _ => (linked_mem _ _).2⟩

theorem cov_comm (f g : Finset E → ℝ) : P.cov r T f g = P.cov r T g f := by
  simp only [cov, mul_comm]

theorem connect_mono (a : V × V) : Monotone (P.connect r a) :=
  fun _ _ h => linked_mono (sup_le_sup_left (links_mono P.ends h) r) a

theorem connect_order {r s : Setoid V} (h : r ≤ s) (a : V × V) (ω : Finset E) :
    P.connect r a ω ≤ P.connect s a ω :=
  linked_mono (sup_le_sup_right h (links P.ends ω)) a

end Model

end Quench.FK
