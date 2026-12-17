import Kpz.ThermalCurrent.SweepRemainder
import Kpz.ThermalCurrent.VertexExact

/-!
# Small changes at a fast gate

At large rapidity the change of the register spin is controlled by the
norm of the physical spin. Conservation makes the bound independent of
the dimension and of the norm of the register spin.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

theorem bracket_norm (X Y : Matrix α α ℂ) :
    ‖adM X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  change ‖X*Y-Y*X‖ ≤ _
  refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
  exact le_of_eq (by ring)

theorem gate_bracket {R Z : Matrix α α ℂ} {r x : ℝ}
    (hr : 0 ≤ r) (he : R = (r:ℂ) • ((x:ℂ) • 1 + Complex.I • Z))
    (M : Matrix α α ℂ) :
    ‖M * R - R * M‖ = r * ‖adM Z M‖ := by
  rw [he, mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul,
    mul_smul_comm, Matrix.mul_one, smul_mul_assoc, Matrix.one_mul, ← smul_sub,
    add_sub_add_left_eq_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr, norm_sub_rev]
  rfl


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)


def scatteringSize (s : ℕ) (u : ℝ) : ℝ :=
  2 * Real.sqrt (F.W s) / Real.sqrt (u^2+F.W s)

theorem scatteringSize_nonneg (s : ℕ) (u : ℝ) : 0 ≤ scatteringSize F s u := by
  unfold scatteringSize
  positivity

variable [NeZero d] [Nonempty (ι s)]

include hs h₁ in
theorem norm_lax_Z : ‖F.Z s‖ = Real.sqrt (F.W s) := by
  have hw := (h₁ s hs).1
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (F.Z s)
  have he : (F.Z s)ᴴ = F.Z s := Zof_herm (F.aux s) _ _
  rw [he,(h₁ s hs).2,norm_smul,norm_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hw] at h
  nlinarith [norm_nonneg (F.Z s), Real.sqrt_nonneg (F.W s), Real.sq_sqrt hw.le]

include hs h₁ in
theorem aux_bracket (v : Fin N → ℝ) :
    ‖adM (F.Z s) (auxHom (ι s) (Fin d) ((F.aux s).act v))‖ ≤
      2 * Real.sqrt (F.W s) * ‖S.V.act v‖ := by
  let X := auxHom (ι s) (Fin d) ((F.aux s).act v)
  let Y := siteHom (ι s) (Fin d) (S.V.act v)
  have h : F.Z s * (X + Y) = (X + Y) * F.Z s :=
    Zof_comm_of (F.aux s) _ _ _ (Xof_comm_act _ v)
  have e : adM (F.Z s) X = -adM (F.Z s) Y := by
    rw [Matrix.mul_add, Matrix.add_mul] at h
    change F.Z s * X - X * F.Z s = -(F.Z s * Y - Y * F.Z s)
    rw [neg_sub, sub_eq_sub_iff_add_eq_add]
    rw [add_comm (Y * F.Z s)]
    exact h
  rw [e,norm_neg]
  refine (bracket_norm ..).trans ?_
  rw [norm_lax_Z F h₁ hs]
  exact mul_le_mul_of_nonneg_left (norm_siteHom _ _) (by positivity)

theorem lax_vertex_cost (v : Fin N → ℝ) :
    vertexCost (laxGate F h₁ s hs u) ((F.aux s).act v) ≤
      scatteringSize F s u * ‖S.V.act v‖ := by
  have hr : 0 ≤ (Real.sqrt (u^2+F.W s))⁻¹ := by positivity
  have he : (laxGate F h₁ s hs u).R = (((Real.sqrt (u^2+F.W s))⁻¹:ℝ):ℂ) •
      ((u:ℂ) • 1 + Complex.I • F.Z s) := by
    rw [laxGate_R,LaxData.R,LaxData.L,Complex.ofReal_inv]
  rw [vertexCost,gate_bracket hr he]
  refine (mul_le_mul_of_nonneg_left (aux_bracket F h₁ hs v) hr).trans ?_
  unfold scatteringSize
  exact le_of_eq (by ring)

theorem change_le_comm [Nonempty α] (R : Gate α d) (i : Fin n) (M : Joint α d n) :
    ‖vertexDelta R i M‖ ≤ ‖M * R.Rg i - R.Rg i * M‖ := by
  have e : vertexDelta R i M = (R.Rg i)ᴴ * (M * R.Rg i - R.Rg i * M) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (R.Rg_unitary i).1, Matrix.one_mul, vertexDelta_apply]
  rw [e]
  refine (norm_mul_le ..).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose, norm_unitary (R.Rg_unitary i).1, one_mul]

theorem change_aux (v : Fin N → ℝ) (i : Fin n) :
    ‖vertexDelta (laxGate F h₁ s hs u) i (auxHom (ι s) _ ((F.aux s).act v))‖ ≤
      scatteringSize F s u * ‖S.V.act v‖ := by
  let R := laxGate F h₁ s hs u
  let Q := auxHom (ι s) (Fin d) ((F.aux s).act v)
  have ha := norm_vertex i (Q * R.R - R.R * Q)
  unfold Q at ha
  rw [map_sub, map_mul, map_mul, thA_aux] at ha
  exact (change_le_comm ..).trans (ha.trans (lax_vertex_cost F h₁ hs u v))

theorem change_norm (i : Fin n) (M : Joint (ι s) d n) :
    ‖vertexDelta (laxGate F h₁ s hs u) i M‖ ≤ scatteringSize F s u * ‖M‖ := by
  have hr : 0 ≤ (Real.sqrt (u^2+F.W s))⁻¹ := by positivity
  refine (change_le_comm ..).trans ?_
  have hg := vertex_gate F h₁ hs u i
  rw [← Complex.ofReal_inv] at hg
  rw [gate_bracket hr hg]
  have ha := (norm_vertex i (F.Z s)).trans_eq (norm_lax_Z F h₁ hs)
  refine (mul_le_mul_of_nonneg_left ((bracket_norm ..).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
      (norm_nonneg M))) hr).trans ?_
  unfold scatteringSize
  exact le_of_eq (by ring)

theorem change_linear (v : Fin N → ℝ) (i : Fin n) :
    ‖vertexDelta (laxGate F h₁ s hs u) i (auxHom (ι s) _ ((F.aux s).act v)) -
      (Complex.I * u / ((u^2+F.W s:ℝ):ℂ)) •
        adM (auxHom (ι s) _ ((F.aux s).act v)) (thA i (F.Z s))‖ ≤
        scatteringSize F s u ^ 2 * ‖S.V.act v‖ := by
  have hd := lax_W_pos F h₁ hs u
  let X := auxHom (ι s) (Fin d) ((F.aux s).act v)
  have ha := norm_vertex i (F.Z s * X - X * F.Z s)
  unfold X at ha
  rw [map_sub, map_mul, map_mul, thA_aux] at ha
  have ht : ‖adM (thA i (F.Z s)) (auxHom (ι s) _ ((F.aux s).act v))‖ ≤
      2 * Real.sqrt (F.W s) * ‖S.V.act v‖ :=
    ha.trans (aux_bracket F h₁ hs v)
  rw [vertex_delta_expansion, sub_right_comm, sub_self, zero_sub, norm_neg,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hz := (norm_vertex i (F.Z s)).trans_eq (norm_lax_Z F h₁ hs)
  refine (mul_le_mul_of_nonneg_left ((bracket_norm ..).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2))
      ht (norm_nonneg _) (by positivity))) (by positivity)).trans ?_
  unfold scatteringSize
  rw [div_pow,Real.sq_sqrt hd.le]
  field_simp
  nlinarith [show 0 ≤ (Real.sqrt (F.W s))^2 * ‖S.V.act v‖ by positivity]

end Kpz.ThermalCurrent
