module

public import Mbl.Heisenberg.Collar.Parameters

/-!
# The rotating family of Hamiltonians

The unperturbed energies are fixed at the base field. The perturbation
contains both the change of the field and the exchange terms. On each
subinterval these matrices are small enough to use the same contours
and the same normalization of the eigenvectors.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

namespace Base

def coeff (p : Base) (x : Point) (i : ℤ) : ℂ :=
  ((p.u^4096)⁻¹ : ℝ) * x.bond i

def exchangePart (p : Base) (Λ : Finset ℤ) (x : Point) : Op Λ :=
  ∑ i ∈ Λ, p.coeff x i • exchange Λ i

def bare (p : Base) (Λ : Finset ℤ) (x : Point) : Op Λ :=
  fieldOp Λ p.ω + x.z • fieldOp Λ p.v

def perturb (p : Base) (Λ : Finset ℤ) (x : Point) : Op Λ :=
  x.z • fieldOp Λ p.v + p.exchangePart Λ x

def model (p : Base) (Λ : Finset ℤ) (x : Point) : Op Λ :=
  fieldOp Λ p.ω + p.perturb Λ x

def forward (p : Base) (Λ : Finset ℤ) (x : Point) : Op Λ :=
  columns (energy Λ 1 p.ω) (p.perturb Λ x)

def backward (p : Base) (Λ : Finset ℤ) (x : Point) : Op Λ :=
  rows (energy Λ 1 p.ω) (p.perturb Λ x)

/-- The change of the diagonal energies on the isolated interval. -/
def correction (p : Base) (Λ : Finset ℤ) (x : Point) : Op Λ :=
  p.backward Λ x * p.model Λ x * p.forward Λ x - p.bare Λ x

/-- A boundary bond after rotating an interval inside the larger volume. -/
def boundary (p : Base) {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (i : ℤ) (x : Point) : Op Γ :=
  embed h (p.backward Λ x) * (p.coeff x i • exchange Γ i) * embed h (p.forward Λ x)

lemma model_eq (p : Base) (Λ : Finset ℤ) (x : Point) :
    p.model Λ x = p.bare Λ x + p.exchangePart Λ x := by
  rw [model,bare,perturb,add_assoc]

end Base

variable {p : Base} {Λ Γ : Finset ℤ} {x : Point}

lemma coeff_norm (h : Large p.u) (hx : Allowed p.u x) (i : ℤ) :
    ‖p.coeff x i‖ ≤ p.u^(-2047:ℤ) := by
  have he : p.u^(-4096:ℤ) = (p.u^4096)⁻¹ := by rw [_root_.zpow_neg,zpow_ofNat]
  rw [Base.coeff,norm_mul,Complex.norm_real,← he,Real.norm_of_nonneg (h.zp _).le]
  exact h.product (norm_nonneg _) le_rfl
    ((hx.bonds i).trans (h.factor (by linarith [h.big]) (by decide : (2048:ℤ) < 2049)))
    (by decide)

lemma scaled_bond_norm (h : Large p.u) (hx : Allowed p.u x) (Γ : Finset ℤ) (i : ℤ) :
    ‖p.coeff x i • exchange Γ i‖ ≤ p.u^(-2047:ℤ) := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (exchange_norm_le _ _)).trans
    (coeff_norm h hx i)

namespace Valid

variable (h : Valid p Λ) (hx : Allowed p.u x)
include h hx

lemma exchange_bound : ‖p.exchangePart Λ x‖ ≤ p.u^(-2046:ℤ) := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    (fun i _ => scaled_bond_norm h.toLarge hx Λ i)).trans ?_)
  rw [nsmul_eq_mul]
  exact h.toLarge.factor h.card_le (by decide)

lemma shift_bound : ‖x.z • fieldOp Λ p.v‖ ≤ p.u^(-126:ℤ) := by
  rw [norm_smul,mul_comm]
  refine (mul_le_mul_of_nonneg_left (hx.field.trans
    (h.toLarge.factor (by linarith [h.toLarge.big]) (by decide : (-128:ℤ) < -127)))
      (norm_nonneg _)).trans ?_
  exact h.toLarge.factor h.direction_bound (by decide)

lemma perturb_bound : ‖p.perturb Λ x‖ ≤ p.u^(-125:ℤ) := by
  exact (norm_add_le _ _).trans
    (h.toLarge.plus (h.shift_bound hx) (h.exchange_bound hx) (by decide) (by decide))

lemma small : Small (p.perturb Λ x) (p.u^64)⁻¹ (p.u^24)⁻¹ := by
  have hp := h.toLarge.pos
  have he : p.u^(-64:ℤ) = (p.u^64)⁻¹ := by rw [_root_.zpow_neg,zpow_ofNat]
  have hr : p.u^(-24:ℤ) = (p.u^24)⁻¹ := by rw [_root_.zpow_neg,zpow_ofNat]
  rw [← he,← hr]
  have hd := h.toLarge.factor h.dim_le (by decide : (-24:ℤ) < -23)
  have hb : 8 * p.u^(-23:ℤ) ≤ 1 :=
    (h.toLarge.factor (by linarith [h.toLarge.big]) (by decide : (-23:ℤ) < 0)).trans_eq
      (zpow_zero _)
  refine ⟨h.toLarge.zp _,(h.toLarge.zp _).le,?_,by linarith,?_⟩
  · linarith [h.toLarge.raise (by decide : (-24:ℤ) ≤ -23)]
  rw [← zpow_add₀ hp.ne',mul_assoc]
  have ha := (mul_le_mul_of_nonneg_left (h.perturb_bound hx) (by unfold dim; positivity :
    0 ≤ dim (Config Λ))).trans (h.toLarge.factor h.dim_le (by decide : (-125:ℤ) < -124))
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)).trans
    (h.toLarge.factor (by linarith [h.toLarge.big]) (by decide))

lemma forward_bound : ‖p.forward Λ x‖ ≤ p.u^(2:ℤ) := by
  refine (columns_bound (h.small hx) h.gaps).trans ?_
  rw [mul_comm]
  have he := (mul_le_mul_of_nonneg_left h.dim_le (by norm_num : (0:ℝ) ≤ 4))
  refine he.trans ?_
  simpa only [zpow_one] using h.toLarge.factor
    (by linarith [h.toLarge.big] : 4 ≤ p.u) (by decide : (1:ℤ) < 2)

lemma backward_bound : ‖p.backward Λ x‖ ≤ p.u^(2:ℤ) := by
  refine (rows_bound (h.small hx) h.gaps).trans ?_
  rw [mul_comm]
  have he := (mul_le_mul_of_nonneg_left h.dim_le (by norm_num : (0:ℝ) ≤ 4))
  refine he.trans ?_
  simpa only [zpow_one] using h.toLarge.factor
    (by linarith [h.toLarge.big] : 4 ≤ p.u) (by decide : (1:ℤ) < 2)

lemma bare_bound : ‖p.bare Λ x‖ ≤ p.u^(3:ℤ) :=
  (norm_add_le _ _).trans (h.toLarge.plus h.field_bound (h.shift_bound hx) (by decide) (by decide))

lemma model_bound : ‖p.model Λ x‖ ≤ p.u^(3:ℤ) :=
  (norm_add_le _ _).trans
    (h.toLarge.plus h.field_bound (h.perturb_bound hx) (by decide) (by decide))

lemma correction_bound : ‖p.correction Λ x‖ ≤ p.u^(8:ℤ) := by
  have hn := (norm_mul_le _ _).trans (h.toLarge.product (norm_nonneg _)
    (h.backward_bound hx) (h.model_bound hx) (by decide : (2:ℤ)+3 ≤ 5))
  have hm := (norm_mul_le _ _).trans (h.toLarge.product (norm_nonneg _)
    hn (h.forward_bound hx) (by decide : (5:ℤ)+2 ≤ 7))
  exact (norm_sub_le _ _).trans (h.toLarge.plus hm (h.bare_bound hx) (by decide) (by decide))

lemma boundary_bound (k : Λ ⊆ Γ) (i : ℤ) : ‖p.boundary k i x‖ ≤ p.u^(8:ℤ) := by
  have hn := (norm_mul_le _ _).trans (h.toLarge.product (norm_nonneg _)
    ((norm_embed_le k _).trans (h.backward_bound hx)) (scaled_bond_norm h.toLarge hx Γ i)
      (by decide : (2:ℤ) + -2047 ≤ 5))
  exact (norm_mul_le _ _).trans (h.toLarge.product (norm_nonneg _)
    hn ((norm_embed_le k _).trans (h.forward_bound hx)) (by decide))

end Valid

end Mbl.Heisenberg.Collar
