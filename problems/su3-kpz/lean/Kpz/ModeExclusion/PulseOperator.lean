import Kpz.ModeExclusion.PulseFourth
import Kpz.ModeExclusion.PulseSchedule
import Kpz.ThermalTransport.TrainCost

/-!
# Size of a single increment in operator norm

Restriction to a finite box makes the increment the readout of one
unitary gate, apart from its scalar part. Thus its operator norm is at
most 1/N for a zero-rapidity row of half-width N.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Kpz.CurrentBound Microscopic Kpz.Fibre Kpz.LaxFamily Real
variable {n a s : ℕ} {S : Kpz.LaxFamily.Setting n d}
  {T : Hs d →L[ℂ] Hs d} {A : Fin n → Hs d}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
  (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)

open Kpz.Profile.Optical
variable {M N k : ℕ} {r : ℝ}


open Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalTransport (sweep_norm)

lemma readout_norm (G : Gate ι d) (j : Fin L) (b : ℤ) :
    ‖toMat b L (readout G j b G.Rᴴ)‖ ≤ 1 := by
  change ‖toMat b L (emb b L (ptrA ((G.Uk j.val)ᴴ * thA j G.Rᴴ * G.Uk j.val)))‖ ≤ 1
  rw [toMat_emb,thA_conjTranspose]
  exact (norm_ptrA _).trans ((sweep_norm (G.Uk_unitary _).1 _).trans_eq
    ((Matrix.l2_opNorm_conjTranspose _).trans (norm_unitary (G.Rg_unitary j).1)))

omit [NeZero d] in
lemma gateScalar_norm (ha : a < d) : ‖gateScalar d a s 0‖ ≤ RectangleModule.halfWidth a s := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : (a:ℝ)*s/d ≤ s := by
    rw [div_le_iff₀ hd,mul_comm (s:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.le) (by positivity)
  rw [gateScalar,Complex.ofReal_zero,zero_sub,norm_neg,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_le,RectangleModule.halfWidth]
  constructor <;> linarith [show 0 ≤ (a:ℝ)*s/d by positivity, Nat.cast_nonneg (α:=ℝ) a]

lemma numerator_op (b : ℤ) (j : Fin L) :
    ‖toMat b L (numerator hS R ha₁ ha 0 (b+j))‖ ≤ RectangleModule.halfWidth a s := by
  let G := R.realGate S hS ha.le ha₁ 0
  let X := toMat b L (numerator hS R ha₁ ha 0 (b+j))
  let c := gateScalar d a s 0
  let N := RectangleModule.halfWidth a s
  have hn : 0 < N := by unfold N RectangleModule.halfWidth;positivity
  have h := readout_norm G j b
  rw [readout_gate hS R ha₁ ha b 0 j,toMat_smul,toMat_sub,toMat_smul,toMat_emb,toMat_smul,
    ←emb_toMat,toMat_emb,norm_smul,readScale,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),rowDenom,sq (0:ℝ),mul_zero,zero_add,
    Real.sqrt_sq hn.le,inv_mul_le_iff₀ hn,mul_one] at h
  have he : ‖(Complex.I * 2) • X‖ ≤ N+N := by
    rw [norm_sub_rev] at h
    exact (norm_le_norm_sub_add ((Complex.I * 2) • X) (c • 1)).trans
      (add_le_add h (by rw [norm_smul,norm_one,mul_one];exact gateScalar_norm ha))
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_ofNat] at he
  rw [←two_mul] at he
  exact le_of_mul_le_mul_left he (by norm_num : (0:ℝ) < 2)

lemma increment_op (hN : a < 2*N) (b : ℤ) (j : Fin L) :
    ‖toMat b L (increment hS (exteriorRectangle ha.le (2*N-a)) ha₁ ha 0 (b+j))‖ ≤ (N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := numerator_op hS (exteriorRectangle ha.le (2*N-a)) ha ha₁ b j
  rw [RectangleModule.halfWidth,Nat.cast_sub hN.le] at h
  push_cast at h
  rw [show ((2*(N:ℝ)-a)+a)/2 = N by ring] at h
  rw [increment,toMat_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    width_exact hN.le,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹)).trans_eq (by field_simp)

lemma matrix_fourth (hN : a < 2*N) (hM : 1 ≤ M) (b : ℤ)
    (hb : b ≤ 0) (hm : ((M*N^2:ℕ):ℤ) ≤ b+L) :
    let X := toMat b L (witness hS ha₁ ha N M)
    ‖emb b L (Xᴴ * X)‖ ≤ 3 := by
  let R := exteriorRectangle ha.le (2*N-a)
  let F := fun i : ℕ => toMat b L (increment hS R ha₁ ha 0 i)
  let X := ∑ i ∈ range (M*N^2), F i
  have hf (i : ℕ) (_ : i < M*N^2) : Last i (emb b L (F i)) :=
    last_project (last_increment hS R ha₁ ha 0 i) b L
  have hk (i : ℕ) (hi : i < M*N^2) : ‖F i‖ ≤ (N:ℝ)⁻¹ := by
    let j : Fin L := ⟨(i-b).toNat,by omega⟩
    have h := increment_op hS ha ha₁ hN b j
    rw [show b+(j.val:ℤ) = i by dsimp [j];omega] at h
    exact h
  have h := fourth_bound hb hm hf (by positivity) hk
  have he : X = toMat b L (mark hS R ha₁ ha 0 (M*N^2)) := by
    have he' : emb b L X = EL (Iv b L) (mark hS R ha₁ ha 0 (M*N^2)) := by
      simp only [X,F,emb_sum,emb_toMat,mark,map_sum]
    rw [← toMat_emb b X,he',←emb_toMat,toMat_emb]
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [witness]
  unfold R at he
  rw [toMat_smul,←he,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,emb_smul,emb_smul,
    norm_smul,norm_smul,norm_star,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),←mul_assoc,←sq,inv_pow,sq_sqrt hM'.le]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  push_cast
  field_simp

lemma witness_fourth (hN : a < 2*N) (hM : 1 ≤ M) :
    ∀ᶠ j : ℕ in atTop,
      let X := toMat (-(j:ℤ)) (2*j+1) (witness hS ha₁ ha N M)
      ‖emb (-(j:ℤ)) (2*j+1) (Xᴴ * X)‖ ≤ 3 := by
  filter_upwards [eventually_ge_atTop (M*N^2)] with j hj
  exact matrix_fourth hS ha ha₁ hN hM _ (by omega) (by omega)

end Kpz.ModeExclusion.Quantum
