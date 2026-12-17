import Kpz.ThermalRegister.CutImagKubo
import Kpz.ThermalState.MarkCurrent

/-!
# Orthogonality of the averaged current to both halves

The bond conservation law realizes the same current using the charge
on either side, with opposite signs. Averaging over imaginary time
therefore gives exact orthogonality to both half algebras, in every
finite free interval and at all real inverse temperatures.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] {η : Bond d} {q : One d}

lemma conserved_bond (hc : η.Conserves q) (j : Fin n) :
    OnBond j (η.bondF 0 (n+1) j.val) (fun x => loc x q) := by
  let f := reindexAlgEquiv ℂ ℂ (cfgEquiv d)
  have he : η.h = toCfg (f.symm η.h) := (f.apply_symm_apply _).symm
  refine onBond_of_comm he j (f.injective ?_)
  change toCfg _ = toCfg _
  rw [toCfg_mul,toCfg_mul,toCfg_add,toCfg_kron_one,toCfg_one_kron,← he]
  exact hc

lemma charge_current (hc : η.Conserves q) (n : ℕ) :
    chainJ η q n = -spinDeriv (chainH η n) (chainQ q n) := by
  have he (i : Fin (edges n)) :
      adM (η.bondF 0 (edges n+1) (i.val:ℤ)) (chainQ q n) =
        if middle n = i then
          adM (η.bondF 0 (edges n+1) (i.val:ℤ)) (loc i.castSucc q) else 0 := by
    simpa only [chainQ,left,cut,Fin.succ_inj] using (conserved_bond hc i).partialSum (cut n)
  rw [chainH,spinDeriv,HZ_bonds,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [← ad_apply,he,sum_ite_eq,mem_univ,ite_true]
  rfl

lemma opposite_current (hc : η.Conserves q) (n : ℕ) :
    chainJ η q n = spinDeriv (chainH η n) (Kpz.Yangian.right (cut n) q) := by
  have he : chainQ q n + Kpz.Yangian.right (cut n) q = ∑ i, loc i q := by
    have hs : (Iio (cut n))ᶜ = Ici (cut n) := by ext i; simp
    rw [chainQ,left,Kpz.Yangian.right,← hs,sum_add_sum_compl]
  have hz := (η.HZ_comm_total hc 0 (edges n+1)).eq
  rw [← he,Matrix.mul_add,Matrix.add_mul] at hz
  rw [charge_current hc,spinDeriv,spinDeriv,← smul_neg]
  exact congrArg (Complex.I • ·) (by rw [chainH,neg_sub,sub_eq_sub_iff_add_eq_add,← hz]; exact add_comm _ _)

variable (β : ℝ) {B : Joint α d (edges n+1)}

lemma Half.orthogonal_current (hc : η.Conserves q) {b : Bool}
    (hb : Half b (n+2) B) :
    gibbs (free η α (edges n)) β
      (Bᴴ * imagAverage (free η α (edges n)) β (siteHom α _ (chainJ η q n))) = 0 := by
  have he (Q : Obs d (edges n+1)) :
      siteHom α _ (spinDeriv (chainH η n) Q) =
        spinDeriv (free η α (edges n)) (siteHom α _ Q) := by
    rw [spinDeriv,map_smul,map_sub,map_mul,map_mul]
    rfl
  cases b
  · rw [opposite_current hc,he]
    apply imaginary_orthogonal
    rw [commutes_site_blocks,Kpz.Yangian.right]
    exact fun i j => Commute.sum_right _ _ _ fun x hx =>
      comm_loc_iff _ (site_block (hb.star x (show cut n ≤ x from mem_Ici.mp hx)) i j) _
  · rw [charge_current hc,map_neg,he,map_neg,Matrix.mul_neg,gibbs_neg,neg_eq_zero]
    apply imaginary_orthogonal
    rw [commutes_site_blocks,chainQ,left]
    exact fun i j => Commute.sum_right _ _ _ fun x hx =>
      comm_loc_iff _ (site_block (hb.star x (show x < cut n from mem_Iio.mp hx)) i j) _

end Auxiliary
end Kpz.ThermalTransport
