import Kpz.ThermalTransport.SweepPairing
import Kpz.ThermalFlow.StackEntry

/-!
# The incoming correction paired with a conserved spin

Conjugate both entries of the commutator by the sweep. In that frame
the spin is a physical observable whose commutator has zero mean.
The first-commutator estimate pays for changing frame.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}


lemma Slow.move [NeZero d] [Nonempty α] {C : Joint α d n} {B : ℝ}
    (hu : Uᴴ * U = 1) (h : Slow S E U)
    (hc : Slow S (2*B*E) C) (hh : ‖C‖ ≤ B) (he : 0 ≤ E) :
    Slow S (4*B*E) (U * C * Uᴴ) := by
  intro Z hZ
  have hn := norm_unitary hu
  have H := ad_sandwich hn (by rw [l2_opNorm_conjTranspose,hn]) (h Z hZ)
    ((unitary_ad _ hu).trans (h Z hZ)) C
  exact H.trans ((add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) he) (hc Z hZ)).trans_eq (by ring))

lemma Slow.commutator {Q : Obs d n} (h : Slow S E U) :
    Slow S (E * (2*‖Q‖)) (adM U (siteHom α _ Q)) := by
  intro Z hZ
  rw [ad_skew U,map_neg,norm_neg,ad_comm (aux_site_comm Z Q)]
  exact (ad_bound ..).trans (by
    rw [mul_comm E]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_siteHom _ _) (by norm_num))
      (h Z hZ) (norm_nonneg _) (by positivity))

lemma ad_move {Z C : Mat α} (hu : Zᴴ * Z = 1) (X : Mat α) :
    Zᴴ * adM (Z * C * Zᴴ) X * Z = adM C (Zᴴ * X * Z) := by
  simp only [ad_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Zᴴ Z,hu,Matrix.one_mul,Matrix.mul_one]

variable [NeZero d] [Nonempty α]

theorem boundary_mean {C : Joint α d n} {Q : Obs d n} {B : ℝ}
    (hu : Uᴴ * U = 1) (h : Slow S E U)
    (hc : Slow S (2*B*E) C) (hh : ‖C‖ ≤ B) (he : 0 ≤ E)
    (hp : Commute P Q) (hm : 0 ≤ M) (ha : Mean P S U M L) :
    ‖contract P (adM C (Uᴴ * siteHom α _ Q * U))‖ ≤
      M * (2*B*‖Q‖) + L * (4*B*E*(2*‖Q‖)) := by
  have hB := (norm_nonneg _).trans hh
  have hb := h.move hu hc hh he
  have hv : ‖U*C*Uᴴ‖ ≤ B := by
    have ht : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]
    simpa only [conjTranspose_conjTranspose] using (sandwich_norm ht C).trans hh
  have hq : ‖adM (U*C*Uᴴ) (siteHom α _ Q)‖ ≤ 2*B*‖Q‖ :=
    (ad_bound ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num))
      (norm_siteHom _ _) (norm_nonneg _) (by positivity))
  have hz : contract P (adM (U*C*Uᴴ) (siteHom α _ Q)) = 0 := by
    rw [ad_apply,map_sub,contract_cycle hp,sub_self]
  have hx := ha.expectation (by positivity : 0 ≤ 4*B*E*(2*‖Q‖))
    hb.commutator
  rw [ad_move hu,hz,sub_zero] at hx
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left hq hm) le_rfl)

theorem stack_mean {η : Bond d} {R : Gate α d} (H : Train η R)
    {P : Obs d (n+1)} {Q : Obs d (n+1)}
    (hu : Slow S E (R.Ug (r:=n+1))) (hi : Slow S E (R.Rg (endSite false n)))
    (hc : Slow S (E*H.B) (H.C n false))
    (he : 0 ≤ E) (hp : Commute P Q) (hm : 0 ≤ M)
    (ha : Mean P S R.Ug M L) (p : ℕ) :
    ‖contract P (adM ((H.stackTrain p).C n false) (swept (R.pow p) Q))‖ ≤
      (p*M) * (2*(p*H.B)*‖Q‖) + (p*L) * (4*(p*H.B)*E*(2*‖Q‖)) := by
  have hb := ((H.stackTrain p).local_term n false).bound
  rw [Train.stackTrain_cost] at hb
  exact boundary_mean (R.pow p).Ug_unitary.1 (hu.stack p)
    (stack_entry H hi hc he p) hb he hp (by positivity) (ha.stack hm p)

end Kpz.ThermalFlow
