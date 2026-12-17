import Kpz.YangianRange.OrderedTrace

/-!
# Exact second moment of a bare ordered spin

Adding the last site gives a term orthogonal to the preceding
ordered sum. Orthogonality of the Lie basis at that site and the
adjoint Casimir give its squared norm. The result is proportional
to the number of unordered pairs of sites.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open SpinTrace

variable {q : One d}

omit [NeZero d] in
lemma ms_casimir (hq : q ∈ lieImage V) :
    (∑ a, ms (adM (V.T a) q)) = G.Cadj * ms q := by
  have h (a : Fin N) : ntr ((adM (V.T a) q)ᴴ * adM (V.T a) q) =
      ntr (qᴴ * adM (V.T a) (adM (V.T a) q)) := by
    rw [← ntr_ad_swap qᴴ (V.T a),ad_apply (V.T a) q,conjTranspose_sub,conjTranspose_mul,
      conjTranspose_mul,V.herm,ad_apply qᴴ]
  simp only [ms,h,← Complex.re_sum,← ntr_sum,← Finset.mul_sum,Tensor.casimir hq,
    mul_smul_comm,ntr_smul,Complex.re_ofReal_mul]

private lemma tensor_inner (P X : Obs d n) (R Y : Obs d m) :
    ntr ((tensor P R)ᴴ * tensor X Y) = ntr (Pᴴ * X) * ntr (Rᴴ * Y) := by
  rw [tensor_eq P R,conjTranspose_mul,← Kpz.Experiment.pad_adjoint,← Kpz.Experiment.pad_adjoint,
    (commute_parts Pᴴ Rᴴ).symm.eq,← tensor_eq,tensor_eq X Y,tensor_front_back]

private lemma last_ms (hq : q ∈ lieImage V) (n : ℕ) :
    ms (∑ a, tensor (sumSpin (adM (V.T a) q) n) (sumSpin (V.T a) 1)) =
      n * (V.cT * G.Cadj * ms q) := by
  rw [ms_sum]
  · calc
      _ = ∑ a, (n:ℝ) * ms (adM (V.T a) q) * V.cT := by
        refine sum_congr rfl fun a _ => ?_
        have hs : ms (sumSpin (adM (V.T a) q) n) = n * ms (adM (V.T a) q) :=
          ms_sites (ntr_comm_zero _ _) id Function.injective_id
        rw [ms,tensor_inner,ntr_ms,hs,ntr_ms]
        have h : ms (sumSpin (V.T a) 1) = V.cT := by
          rw [sumSpin,Fin.sum_univ_one,ms_loc,ms,V.herm,V.trace_orth,ite_eq_left rfl,
            Complex.ofReal_re]
        rw [h,← Complex.ofReal_mul,Complex.ofReal_re]
      _ = _ := by rw [← sum_mul,← mul_sum,ms_casimir hq]; ring
  intro i _ j _ hij
  have h (a : Fin N) : sumSpin (V.T a) 1 = loc 0 (V.T a) := by rw [sumSpin,Fin.sum_univ_one]
  rw [tensor_inner,h,h,conjTranspose_loc,V.herm,loc_mul_loc,ntr_loc,V.trace_orth,ite_eq_right hij,mul_zero]

private lemma step_ms (hq : q ∈ lieImage V) (n : ℕ) :
    ms (ordered V q (n+1)) = ms (ordered V q n) + n * (V.cT * G.Cadj * ms q) := by
  have h : ordered V q 1 = 0 := by
    rw [ordered_eq_sites,Fin.sum_univ_one,
      show Iio (0 : Fin 1) = ∅ from Finset.eq_empty_of_forall_notMem fun i h => by
        have := mem_Iio.mp h
        omega, sum_empty,smul_zero]
  rw [split_ordered,h,map_zero,add_zero,ms_add_orth]
  · rw [ms_pad (by omega),neg_smul]
    have hn (X : Obs d (n+1)) : ms (-X) = ms X := by
      rw [ms,conjTranspose_neg,neg_mul_neg]
      rfl
    rw [hn,ms_I,last_ms hq]
  rw [← Kpz.Experiment.pad_adjoint,mul_smul_comm,ntr_smul,Finset.mul_sum,ntr_sum]
  simp only [trace_front_cross _ _ (trace_spin_zero (V.ntr_T _) _),
    sum_const_zero,mul_zero]

theorem ordered_ms (hq : q ∈ lieImage V) (L : ℕ) :
    ms (ordered V q L) = (L:ℝ) * (L-1:ℝ) / 2 * (V.cT * G.Cadj * ms q) := by
  induction L with
  | zero => simp [ordered_eq_sites,ms_zero]
  | succ n ih =>
    rw [step_ms hq,ih,Nat.cast_succ]
    ring

end Kpz.Yangian.Range
