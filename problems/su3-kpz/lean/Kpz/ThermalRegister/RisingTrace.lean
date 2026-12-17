import Kpz.ThermalRegister.RisingGate

/-!
# Projecting an even gate coefficient onto local spin

A vanishing symmetric cubic trace turns the projection of the square
of the coupling into a commutator, so it gains a factor of 1/s.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

def SpinSkew (V : Rep G (Fin d)) : Prop :=
  ∀ a b c, ntr (V.T a * (V.T b * V.T c)) = -ntr (V.T a * (V.T c * V.T b))

lemma SpinSkew.triple (hv : SpinSkew V) (a b c : Fin N) :
    ntr (V.T a * (V.T b * V.T c)) =
      (Complex.I * V.cT / 2) * (G.f b c a:ℂ) := by
  have he := congrArg (fun X => ntr (V.T a * X)) (V.comm b c)
  simp only [mul_sub,ntr_sub,Matrix.mul_smul,Finset.mul_sum,ntr_smul,ntr_sum,
    V.trace_orth,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true] at he
  linear_combination (norm := ring) he/2 + (hv a b c)/2

theorem spin_bracket (a : Fin N) :
    ∑ b, ∑ c, (G.f b c a:ℂ) • adM (P.T b) (P.T c) =
      (Complex.I * G.Cadj:ℂ) • P.T a := by
  have he (f : Fin N → Fin N → Fin N → Mat α) :
      ∑ b, ∑ c, ∑ e, f b c e = ∑ e, ∑ b, ∑ c, f b c e := by
    calc
      _ = ∑ b, ∑ e, ∑ c, f b c e := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  simp_rw [P.bracket,Finset.smul_sum,smul_smul]
  rw [he]
  have h₀ (e : Fin N) : ∑ b, ∑ c, (G.f b c a:ℂ) * (Complex.I * G.f b c e)
      = Complex.I * ((∑ b, ∑ c, G.f b c a * G.f b c e:ℝ):ℂ) := by
    push_cast
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [← Finset.sum_smul,h₀,G.casimir12,apply_ite Complex.ofReal]
  simp [mul_ite,ite_smul]

lemma project_square (hk : SpinSkew V) (a : Fin N) :
    contract (V.T a) (P.X * P.X) =
      (-(G.Cadj:ℂ)*V.cT/4) • P.T a := by
  have he : (2:ℂ) • contract (V.T a) (P.X * P.X) =
      (Complex.I*V.cT/2:ℂ) • ∑ b, ∑ c, (G.f b c a:ℂ) • adM (P.T b) (P.T c) := by
    simp only [X,coupling,Finset.sum_mul,Finset.mul_sum,map_sum,contract_eq,
      siteHom_apply,← mul_kronecker_mul,Matrix.one_mul,trR_kron,hk.triple,ad_apply,
      smul_sub,Finset.sum_sub_distrib,smul_smul,Finset.smul_sum]
    conv_rhs => lhs; rw [sum_comm]
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [G.f_anti b c a,Complex.ofReal_neg]
    module
  rw [P.spin_bracket,smul_smul,show (Complex.I*V.cT/2:ℂ) * (Complex.I * G.Cadj) =
    2 * (-(G.Cadj:ℂ)*V.cT/4) by linear_combination (V.cT:ℂ)*G.Cadj/2 * Complex.I_sq] at he
  exact (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)) (by beta_reduce; rwa [smul_smul])

def cubicMoment (V : Rep G (Fin d)) (h : ℝ) := ((h:ℂ)-G.Cadj/4)*V.cT

theorem project_shift (hk : SpinSkew V) (a : Fin N) :
    contract (V.T a) (P.W * P.W) = cubicMoment V h • P.T a := by
  have he : contract (V.T a) (1 : PairM α (Fin d)) = 0 := by
    rw [← map_one (auxHom α (Fin d)),contract_aux,V.ntr_T,zero_smul]
  change contract _ ((P.X + (h/2:ℂ) • 1) * (P.X + (h/2:ℂ) • 1)) = _
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,
    map_smul,map_add,he,smul_zero,P.project_square hk,show contract (V.T a) P.X =
    (V.cT:ℂ) • P.T a from contract_coupling P.T a,cubicMoment]
  module

def amplitude (V : Rep G (Fin d)) (s : ℕ) (h u : ℝ) :=
  -scalarC s h u * (s:ℂ)⁻¹ * cubicMoment V h

lemma amplitude_bound (V : Rep G (Fin d)) (hh : 0 < h) (hs : 1 ≤ s)
    {u : ℝ} (hu : (s:ℝ) ≤ u) :
    ‖amplitude V s h u‖ ≤ (s:ℝ)⁻¹*‖cubicMoment V h‖ := by
  rw [amplitude,norm_mul,norm_mul,norm_neg,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (scalar_bounds hh hs hu).2.2.1) (norm_nonneg _)

theorem project_gate [NeZero d] (hk : SpinSkew V) (u : ℝ) (i : Fin n) (a : Fin N) :
    (SU α i).ptr (siteHom α _ (loc i (V.T a)) * P.partA u i) =
    amplitude V s h u • auxHom α _ (P.letter false a) := by
  have he : contract (V.T a) (1 : PairM α (Fin d)) = 0 := by
    rw [← map_one (auxHom α (Fin d)),contract_aux,V.ntr_T,zero_smul]
  have hi (M : PairM α (Fin d)) :
      (SU α i).ptr (siteHom α _ (loc i (V.T a)) * thA i M) =
      auxHom α _ (contract (V.T a) M) := by
    rw [← thA_site,← map_mul,Gate.ptr_thA]
    rfl
  have ha : P.partA u i = thA i (scalarA s h u • 1 - scalarC s h u •
      (P.scaled false * P.scaled false)) := by simp [partA]
  rw [ha,hi]
  simp only [map_sub,map_smul,he,smul_zero,scaled,Bool.false_eq_true,ite_false,
    Matrix.smul_mul,Matrix.mul_smul,P.project_shift hk,letter,amplitude]
  rw [map_zero]
  module

end Kpz.ThermalCurrent.Quadratic

