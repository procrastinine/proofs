import Kpz.ModeExclusion.PulseDelay

/-!
# Hilbert norm estimates for a delayed register observation
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}
open Kpz.CurrentBound Kpz.Rows.Gate Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalCurrent (norm_spin norm_register)
open Kpz.ThermalTransport (sweep_norm sweep_op)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Gate ι d)
open Kpz.Profile.Cut.Contact
open scoped Kronecker

lemma register_pair (Q : Mat ι) (X : Obs d L) :
    normalizedHS (auxHom ι _ Q * siteHom ι _ X) = normalizedHS Q * normalizedHS X := by
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (mul_nonneg (normalizedHS_nonneg _)
    (normalizedHS_nonneg _))).mp
  rw [normalizedHS_sq,auxHom_apply,siteHom_apply,←mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,conjTranspose_kronecker,←mul_kronecker_mul,
    trace_tensor,tau_square,tau_square,←Complex.ofReal_mul,Complex.ofReal_re,mul_pow]

lemma fed_bound (Q : Mat ι) (x : Hs d) (n : ℕ) :
    ‖fedAt G Q x n‖ ≤ normalizedHS Q * ‖x‖ := by
  rw [fedAt,norm_emb,←normalizedHS_eq_nrmA,Gate.Tb]
  apply (normalizedHS_ptrA _).trans
  rw [normalizedHS_conj G.Ug_unitary.2,register_pair,normalizedHS_eq_nrmA,cutMat,
    ← norm_emb (1-(n:ℤ)),emb_toMat]
  exact mul_le_mul_of_nonneg_left (Kpz.Rows.norm_EL_le _ _) (normalizedHS_nonneg _)

lemma feed_bound (Q : Mat ι) (hx : Past x) (hu : Regular G.Trow) :
    ‖feed G Q x‖ ≤ normalizedHS Q * ‖x‖ :=
  le_of_tendsto (feed_limit G Q hx hu).norm (.of_forall (fed_bound G Q x))

lemma feed_difference (Q : Mat ι) (hx : Past x) (hy : Past y) (hu : Regular G.Trow) :
    ‖feed G Q x - feed G Q y‖ ≤ normalizedHS Q * ‖x-y‖ := by
  apply le_of_tendsto ((feed_limit G Q hx hu).sub (feed_limit G Q hy hu)).norm
  refine .of_forall fun n => ?_
  have e : fedAt G Q (x-y) n = fedAt G Q x n - fedAt G Q y n := by
    simp only [fedAt,cutMat,toMat_sub,Gate.Tb,map_sub,Matrix.mul_sub,
      Matrix.sub_mul,ptrA_sub',emb_sub]
  rw [←e]
  exact fed_bound _ _ _ _

lemma delayed_prefix (Q : Mat ι) (j : ℕ) {n : ℕ} (h : j ≤ n) :
    cutMat n (G.bn Q (-(j:ℤ))) =
      ptrA ((G.Uk (n-j))ᴴ * auxHom ι _ Q * G.Uk (n-j)) := by
  have hh := projected_prefix G Q (1-(n:ℤ)) (Nat.sub_le n j)
  rw [show 1-(n:ℤ)+((n-j:ℕ):ℤ)-1 = -(j:ℤ) by omega,←emb_toMat] at hh
  apply_fun toMat (1-(n:ℤ)) n at hh
  rw [toMat_emb,toMat_emb] at hh
  exact hh

theorem Past.delay (Q : Mat ι) (j : ℕ) : Past (G.bn Q (-(j:ℤ))) := by
  let f n := ‖cutMat n (G.bn Q (-(j:ℤ)))‖
  refine ⟨HL_mono (Set.Iic_subset_Iic.mpr (by omega)) (G.bn_mem _),
    max ‖Q‖ (∑ n ∈ range j, f n),?_⟩
  intro n
  by_cases h : j ≤ n
  · rw [delayed_prefix G Q j h]
    exact le_max_of_le_left ((norm_ptrA _).trans ((sweep_norm (G.Uk_unitary _).1
      _).trans (norm_register _)))
  · exact le_max_of_le_right (single_le_sum (f:=f) (fun i _ => norm_nonneg _)
      (mem_range.mpr (lt_of_not_ge h)))

theorem Past.cut (Q : Mat ι) : Past (G.bn Q 0) := by simpa using Past.delay G Q 0

end Kpz.ModeExclusion.Quantum
