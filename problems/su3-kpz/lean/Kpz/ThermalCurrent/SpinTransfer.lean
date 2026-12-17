import Kpz.ThermalCurrent.VertexLocal

/-!
# From a one-site spin response to an ordered pair

A traced one-site response fixes the coefficient of the two-site
ordered sum. The first-order term in the later gate only needs to be
a scalar multiple of the commutator with the spin coupling.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


variable {n : ℕ} {a : ℂ}

def SpinTransfer (A : Rep G α) (V : Rep G (Fin d)) (R : Gate α d) (a : ℂ) :=
  ∀ v, ptrA (R.Rᴴ * auxHom α _ (A.act v) * R.R - auxHom α _ (A.act v)) = a • V.act v

namespace SpinTransfer

theorem spin (h : SpinTransfer A V R a) (i : Fin n) (v : Fin N → ℝ) :
    ptrA (vertexDelta R i (auxHom α _ (A.act v))) = a • loc i (V.act v) := by
  rw [ptrA_vertex_delta,h,loc_smul]

theorem bracket (h : SpinTransfer A V R a) (i : Fin n) (v : Fin N → ℝ) (b : Fin N) :
    ptrA (vertexDelta R i (auxHom α _ (adM (A.T b) (A.act v)))) =
      a • loc i (adM (V.T b) (V.act v)) := by
  rw [ad_apply,ad_apply,A.comm_act,V.comm_act,map_smul,map_smul,
    Kpz.Rows.ptrA_smul,h.spin,loc_smul,smul_comm]

theorem coupling_ad (A : Rep G α) (V : Rep G (Fin d)) (j : Fin n) (X : Matrix α α ℂ) :
    adM (auxHom α _ X) (vertexCoupling A (fun b => loc j (V.T b))) =
      -(∑ b, auxHom α _ (adM (A.T b) X) * siteHom α _ (loc j (V.T b))) := by
  rw [vertexCoupling,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [ad_mul,ad_eq_zero (aux_site_comm _ _),Matrix.mul_zero,add_zero,ad_skew,
    Matrix.neg_mul,ad_apply,ad_apply,map_sub,map_mul,map_mul]

variable {b : ℂ} {Y : Fin n → Joint α d n} {v : Fin N → ℝ}

theorem pair (h : SpinTransfer A V R a)
    (hy : ∀ j : Fin n, Y j = (Complex.I * b) • adM (auxHom α _ (A.act v))
      (vertexCoupling A (fun k => loc j (V.T k)))) {i j : Fin n} (hij : i ≠ j) :
    ptrA (vertexDelta R i (Y j)) =
      (a*b) • (-Complex.I • adM (sites V i j) (loc i (V.act v))) := by
  rw [hy,coupling_ad,map_smul,map_neg,map_sum,← ptrAL_apply,map_smul,map_neg,map_sum]
  simp_rw [ptrAL_apply,vertex_delta_joint _ hij,h.bracket,smul_mul_assoc,← Finset.smul_sum]
  rw [← sites_ad V hij,← neg_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem pair_sum (h : SpinTransfer A V R a)
    (hy : ∀ j : Fin n, Y j = (Complex.I * b) • adM (auxHom α _ (A.act v))
      (vertexCoupling A (fun k => loc j (V.T k)))) :
    ptrA (∑ j : Fin n, ∑ i ∈ Iio j, vertexDelta R i (Y j)) =
      (a*b) • ordered V (V.act v) n := by
  rw [← ptrAL_apply,map_sum,ordered_eq_sites,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum,Finset.smul_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h.pair hy (ne_of_lt (mem_Iio.mp hi))

theorem spin_sum (h : SpinTransfer A V R a) (v : Fin N → ℝ) (n : ℕ) :
    ptrA (∑ i : Fin n, vertexDelta R i (auxHom α _ (A.act v))) =
      a • Block.sumSpin (V.act v) n := by
  rw [← ptrAL_apply,map_sum,Block.sumSpin,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => h.spin i v

end SpinTransfer
end Kpz.ThermalCurrent
