import Kpz.ModeExclusion.PulseDual
import Kpz.ThermalTransport.Squares
import Kpz.ThermalCurrent.VertexNorm
import Kpz.Profile.LimitScalar

/-!
# The multiplicative error of a compressed row

Only one factor has to be close in Hilbert norm to its partial trace.
This estimate handles both a physical matrix and a register charge on
the remaining factor.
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

def loss (Z : Mat (ι × Cfg d L)) :=
  normalizedHS (Z - siteHom ι _ (ptrA Z))

omit [NeZero d] in
lemma loss_sq (Z : Mat (ι × Cfg d L)) :
    loss Z ^ 2 = normalizedHS Z ^ 2 - normalizedHS (ptrA Z) ^ 2 := by
  rw [←norm_site (α := ι) (ptrA Z)]
  simp only [loss,normalizedHS,div_pow,hn_sq_pyth Z,add_div,add_sub_cancel_right]

lemma product_loss (A B : Mat (ι × Cfg d L)) :
    normalizedHS (ptrA (A*B) - ptrA A * ptrA B) ≤ ‖A‖ * loss B := by
  rw [← ptrA_mul_siteHom,← ptrA_sub',← Matrix.mul_sub]
  exact (normalizedHS_ptrA _).trans (hs_mul_left _ _)

omit [NeZero d] [Nonempty ι] in
lemma unstack (A B : Mat (ι × Cfg d L)) :
    G.Ugᴴ * (A*B) * G.Ug = G.Ugᴴ * A * G.Ug * (G.Ugᴴ * B * G.Ug) := by
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc G.Ug G.Ugᴴ,G.Ug_unitary.2,Matrix.one_mul]

def rowLoss (X : Obs d L) := loss (G.Ugᴴ * siteHom ι _ X * G.Ug)

lemma rowLoss_square (a : ℤ) (X : Obs d L) :
    rowLoss G X ^ 2 = ‖emb a L X‖^2 - ‖emb a L (G.TcU X)‖^2 := by
  rw [rowLoss,loss_sq,normalizedHS_conj G.Ug_unitary.2,norm_site,
    norm_emb,norm_emb,←normalizedHS_eq_nrmA,←normalizedHS_eq_nrmA]
  rfl

lemma channel_defect (a : ℤ) (X Y : Obs d L) :
    ‖emb a L (G.TcU (X*Y)) - emb a L (G.TcU X * G.TcU Y)‖ ≤
      ‖X‖ * rowLoss G Y := by
  rw [←emb_sub,norm_emb,←normalizedHS_eq_nrmA,Gate.TcU,map_mul,unstack G]
  exact (product_loss _ _).trans (mul_le_mul_of_nonneg_right
    ((sweep_norm G.Ug_unitary.1 _).trans (norm_siteHom _ _)) (normalizedHS_nonneg _))

lemma cut_defect (a : ℤ) (Q : Mat ι) (X : Obs d L) :
    ‖emb a L (G.Tb Q X) - emb a L (G.Tb Q 1 * G.TcU X)‖ ≤
      ‖Q‖ * rowLoss G X := by
  rw [←emb_sub,norm_emb,←normalizedHS_eq_nrmA,Gate.Tb,Gate.Tb,map_one,Matrix.mul_one,unstack G]
  exact (product_loss _ _).trans (mul_le_mul_of_nonneg_right
    (norm_spin _ _ _) (normalizedHS_nonneg _))

lemma bound_cut (Q : Mat ι) (L : ℕ) : ‖G.Tb (r := L) Q 1‖ ≤ ‖Q‖ := by
  rw [Gate.Tb,map_one,Matrix.mul_one]
  exact (norm_ptrA _).trans (norm_spin _ _ _)

lemma rowLoss_limit {z : ℕ → ℤ} {n : ℕ → ℕ} {A : ∀ i, Obs d (n i)}
    (hx : Tendsto (fun i => emb (z i) (n i) (A i)) atTop (𝓝 x))
    (hy : Tendsto (fun i => emb (z i) (n i) (G.TcU (A i))) atTop (𝓝 y))
    (he : ‖y‖ = ‖x‖) : Tendsto (fun i => rowLoss G (A i)) atTop (𝓝 0) := by
  have h := ((hx.norm.pow 2).sub (hy.norm.pow 2)).sqrt
  rw [he,sub_self,Real.sqrt_zero] at h
  exact h.congr fun i => by
    rw [← rowLoss_square,Real.sqrt_sq (show 0 ≤ rowLoss G (A i) from normalizedHS_nonneg _)]

end Kpz.ModeExclusion.Quantum
