import Kpz.ThermalRegister.SpinOverlap

/-!
# The negative and zero grades of a cominuscule direction

The adjoint action has eigenvalues among minus one, zero and one.
The same cubic equation holds for its commutator on generators.
In particular a generator cannot directly connect opposite grades.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

def negGrade (W : One N) := (1/2:ℂ) • (W*W-W)
def midGrade (W : One N) := (1:One N)-W*W

lemma negGrade_herm {W : One N} (hw : Wᴴ=W) : (negGrade W)ᴴ=negGrade W := by
  simp [negGrade,hw]

lemma negGrade_eigen {W : One N} (hw : W*W*W=W) : W*negGrade W = -negGrade W := by
  rw [negGrade,mul_smul_comm,mul_sub,← Matrix.mul_assoc,hw,← neg_sub (W*W),smul_neg]

lemma negGrade_idem {W : One N} (hw : W*W*W=W) :
    negGrade W * negGrade W = negGrade W := by
  conv_lhs => lhs; rw [negGrade]
  rw [smul_mul_assoc,sub_mul,Matrix.mul_assoc,negGrade_eigen hw,Matrix.mul_neg,
    negGrade_eigen hw,neg_neg]
  module

lemma adjoint_act (hb : IsAdjoint B) (x : Fin N → ℝ) :
    B.act x = adH S.𝔤 x := by
  unfold IsAdjoint at hb
  ext i j
  simp only [Rep.act,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hb,
    adH,Matrix.of_apply,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma adjoint_transpose (hb : IsAdjoint B) (a : Fin N) : (B.T a)ᵀ = -B.T a := by
  unfold IsAdjoint at hb
  ext i j
  rw [transpose_apply,Matrix.neg_apply,hb,hb,S.𝔤.f_anti23 a j i,
    Complex.ofReal_neg,mul_neg,neg_neg]

lemma grade_transpose (hb : IsAdjoint B) (x : Fin N → ℝ) : (B.act x)ᵀ = -B.act x := by
  simp only [Rep.act,transpose_sum,transpose_smul,adjoint_transpose hb,smul_neg,
    Finset.sum_neg_distrib]

lemma trace_gen (hb : IsAdjoint B) (a : Fin N) (v : Fin N → ℂ) :
    trace (B.T a * B.lc v) = (S.𝔤.Cadj:ℂ)*v a := by
  have ht := B.ntr_T_lc a v
  rw [ntr,Fintype.card_fin] at ht
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast S.N_pos.ne'
  rw [← mul_inv_cancel_left₀ hn (trace _),ht,← adjoint_size hb,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  ring

def axis (a : Fin N) : Fin N → ℂ := fun e => if a=e then 1 else 0

lemma axis_lc (B : Rep S.𝔤 (Fin N)) (a : Fin N) :
    B.lc (axis a) = B.T a := by
  unfold axis
  rw [B.lc_single,one_smul]

lemma trace_axis (hb : IsAdjoint B) (a b : Fin N) :
    trace (B.T a * B.T b) = if a=b then (S.𝔤.Cadj:ℂ) else 0 := by
  have ht := trace_gen hb a (axis b)
  rw [axis_lc] at ht
  simpa only [axis,mul_ite,mul_one,mul_zero,eq_comm] using ht

lemma axis_mul (W : One N) (a b : Fin N) : (W *ᵥ axis b) a = W a b := by
  simp [axis, Matrix.mulVec,dotProduct]

lemma double_grade (hb : IsAdjoint B) (x : Fin N → ℝ) (a : Fin N) :
    adM (B.act x) (adM (B.act x) (B.T a)) = B.lc ((B.act x * B.act x) *ᵥ axis a) := by
  rw [← mulVec_mulVec,adjoint_act hb x]
  rw [← B.comm_act_lc x,← B.comm_act_lc x,axis_lc,← adjoint_act hb x,ad_apply,ad_apply]

lemma cubic_commutator (hb : IsAdjoint B)
    (hw : B.act x*B.act x*B.act x=B.act x) (a : Fin N) :
    adM (B.act x) (adM (B.act x) (adM (B.act x) (B.T a))) =
      adM (B.act x) (B.T a) := by
  rw [double_grade hb,ad_apply,B.comm_act_lc,← adjoint_act hb x,mulVec_mulVec,
    ← Matrix.mul_assoc,hw,adjoint_act hb x,← B.comm_act_lc x]
  rw [axis_lc,ad_apply,adjoint_act hb x]

lemma cubic_sandwich {W M : One N} (hw : W*W*W=W)
    (hc : adM W (adM W (adM W M)) = adM W M) :
    W*M*W = W*W*M*(W*W) := by
  have ha : adM W (adM W (adM W M)) =
      W*W*W*M - M*(W*W*W) - (3:ℂ) • (W*W*M*W - W*M*(W*W)) := by
    rw [ad_apply,ad_apply,ad_apply,show (3:ℂ) = 1+1+1 by norm_num]
    simp only [add_smul,one_smul]
    noncomm_ring
  rw [hw,hc,← ad_apply] at ha
  have hh := sub_eq_self.mp ha.symm
  have he := sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))
  have hu := congrArg (fun V => W*V) he
  simpa only [← Matrix.mul_assoc,hw] using hu

end Casimir

end Kpz.ThermalRegister
