import Kpz.ModeExclusion.PulseForecast
import Kpz.Singlet.Anchored

/-!
# Prediction on the two sides of a delay

Up to the delay the second charge is the only future observable,
so conditioning on the past multiplies the correlation by its
one-site eigenvalue at each step. Beyond the delay the remaining
correlation is that of the coincident stacked observation.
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
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  (H : Gate κ d) (Q : Mat ι) (P : Mat κ)

variable {q : Mat (Fin d)} {δ : ℂ}

lemma delayed_before (hu : Regular H.Trow) (hc : H.ChargeGate P q δ)
    (hx : x ∈ HL (Set.Iic 0)) {i j : ℕ} (hi : i ≤ j) :
    ⟪x,Sh i (feed H P (G.bn Q (-(j:ℤ))))⟫_ℂ =
      δ^i * ⟪x,feed H P (G.bn Q (-((j-i:ℕ):ℤ)))⟫_ℂ := by
  rw [←inner_smul_right,←sub_eq_zero,←inner_sub_right]
  let v := H.Trow (G.bn Q (-((j-i:ℕ):ℤ)))
  have hv : v ∈ HL (Set.Iic 0) := H.Trow_mem_Iic (Past.delay G Q (j-i)).support
  have h0 : ∀ z ∈ HL (Set.Iic 0), ⟪z, Sh i (H.bn P 0) - δ^i • H.bn P 0⟫_ℂ = 0 := by
    intro z hz
    rw [inner_sub_right,inner_Sh,inner_shift_power hc hz,inner_smul_right,sub_self]
  have he := pair_shift (delayed_pair G H Q P hu j) i
  have hf : Sh i (H.Trow (G.bn Q (-(j:ℤ)))) = v := by
    unfold v
    rw [←H.Trow_Sh,bn_translate,Sh_add,←bn_translate,
      show (i:ℤ) + -(j:ℤ) = -((j-i:ℕ):ℤ) by omega]
  rw [hf] at he
  apply conditional_zero h0 hv hx
  rw [map_sub,map_smul,he,delayed_pair G H Q P hu,map_sub,_root_.sub_apply,
    map_smul,_root_.smul_apply]

lemma delayed_after (hu : Regular H.Trow) (hc : H.ChargeGate P q δ)
    (hx : x ∈ HL (Set.Iic 0)) (i j : ℕ) :
    ⟪x,Sh ((j+i:ℕ):ℤ) (feed H P (G.bn Q (-(j:ℤ))))⟫_ℂ =
      δ^j * ⟪x,(directed G H).bn (auxHom ι κ Q * siteHom ι κ P) i⟫_ℂ := by
  have hx' : Sh (-(i:ℤ)) x ∈ HL (Set.Iic 0) :=
    HL_mono (Set.Iic_subset_Iic.mpr (by omega)) (Kpz.Singlet.Sh_mem_Iic hx _)
  rw [add_comm j i,Nat.cast_add,←Sh_add,inner_Sh,delayed_before G H Q P hu hc hx' le_rfl,
    Nat.sub_self,Nat.cast_zero,neg_zero,feed_zero G H Q P hu,←inner_Sh,←bn_translate]

end Kpz.ModeExclusion.Quantum
