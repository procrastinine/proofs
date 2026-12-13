module

public import Quench.FK.Spin
public import Quench.FK.Order

/-!
# The energy of a Potts pair

Forcing two spins equal adds an identification before taking the
colour sum. In a bond covariance there is a contribution from two
distinct components visiting both measured pairs.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Potts bond normalized to have mean equal to connection probability. -/
def bond (a : V × V) (c : V → C) :=
  (q C * δ (c a.1) (c a.2) - 1) / (q C - 1)

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

theorem impose (s : Setoid V) (f : (V → C) → ℝ) :
    P.spinTotal r T (fun c => if s ≤ Setoid.ker c then f c else 0) =
      P.spinTotal (r ⊔ s) T f := by
  unfold spinTotal
  rw [colour_append]
  simp only [mul_ite, mul_zero]

theorem impose_pair (a : V × V) (f : (V → C) → ℝ) :
    P.spinTotal r T (fun c => δ (c a.1) (c a.2) * f c) =
      P.spinTotal (r ⊔ wire a) T f := by
  rw [← impose]
  simp [wire_ker, δ, ite_mul]

theorem equality_factor (hq : P.q = Potts.q C) (a : V × V) (f : (V → C) → ℝ) :
    P.q * P.spinMean r T (fun c => δ (c a.1) (c a.2) * f c) =
      P.factor r T a * P.spinMean (r ⊔ wire a) T f := by
  rw [spinMean, spinMean, impose_pair, P.spin_partition _ _ hq, P.spin_partition _ _ hq,
    ← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff (P.Z_pos _ _).ne' (P.Z_pos _ _).ne']
  linear_combination P.spinTotal (r ⊔ wire a) T f * (P.merge_partition r T a)

theorem mixed_bond (hq : P.q = Potts.q C) (a : V × V) (f : (V → C) → ℝ) :
    P.spinMean r T (fun c => bond a c * f c) =
      (P.factor r T a * P.spinMean (r ⊔ wire a) T f - P.spinMean r T f) / (P.q - 1) := by
  have he : (fun c => bond a c * f c) = (fun c =>
      (P.q - 1)⁻¹ * (P.q * (δ (c a.1) (c a.2) * f c) - f c)) := by
    funext c
    unfold bond
    rw [← hq]
    ring
  rw [he, spin_mean_mul, spin_mean_sub, spin_mean_mul, equality_factor _ _ _ hq,
    div_eq_inv_mul]

theorem spin_one (hq : P.q = Potts.q C) :
    P.spinMean r T (fun _ : V → C => 1) = 1 := by
  rw [spinMean, P.spin_partition _ _ hq, div_self (P.Z_pos _ _).ne']

theorem bond_mean (hq : P.q = Potts.q C) (hp : 1 < P.q) (a : V × V) :
    P.spinMean r T (bond (C := C) a) = P.prob r T a := by
  have he := P.mixed_bond r T hq a (fun _ => 1)
  simp only [mul_one, P.spin_one _ _ hq] at he
  rw [he, factor, div_eq_iff (sub_pos.mpr hp).ne']
  ring

theorem bond_covariance (hq : P.q = Potts.q C) (hp : 1 < P.q)
    (a : V × V) (f : (V → C) → ℝ) :
    P.spinCov r T (bond a) f =
      P.factor r T a / (P.q - 1) * (P.spinMean (r ⊔ wire a) T f - P.spinMean r T f) := by
  rw [spinCov, mixed_bond _ _ _ hq, bond_mean _ _ _ hq hp, factor]
  have h := (sub_pos.mpr hp).ne'
  field_simp
  ring

theorem bond_pair (hq : P.q = Potts.q C) (hp : 1 < P.q) (a b : V × V) :
    P.spinCov r T (bond (C := C) a) (bond b) =
      P.factor r T a / (P.q - 1) * (P.prob (r ⊔ wire a) T b - P.prob r T b) := by
  rw [bond_covariance _ _ _ hq hp, bond_mean _ _ _ hq hp, bond_mean _ _ _ hq hp]

theorem bond_decomposition (hq : P.q = Potts.q C) (hp : 1 < P.q) (a b : V × V) :
    P.spinCov r T (bond (C := C) a) (bond b) =
      P.cov r T (P.connect r a) (P.connect r b) +
      P.mean r T (fun ω => joinGain (r ⊔ links P.ends ω) a b) / (P.q - 1) := by
  rw [bond_pair _ _ _ hq hp, div_mul_eq_mul_div, merge_gain, add_div,
    mul_div_cancel_left₀ _ (sub_pos.mpr hp).ne']

theorem bond_nonneg (hq : P.q = Potts.q C) (hp : 1 < P.q) (a b : V × V) :
    0 ≤ P.spinCov r T (bond (C := C) a) (bond b) := by
  rw [bond_decomposition _ _ _ hq hp]
  exact add_nonneg (P.cov_nonneg T r (P.connect_mono _ _) (P.connect_mono _ _))
    (div_nonneg (P.mean_nonneg r T fun _ _ => joinGain_nonneg _ _ _) P.qm_nonneg)

end Model

end Quench.FK
