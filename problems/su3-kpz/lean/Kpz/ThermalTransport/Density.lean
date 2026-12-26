import Kpz.ThermalTransport.Representation
import Kpz.ThermalTransport.Charge

/-!
# A nearest-neighbor spin and its transported charge

The local current is fixed by the same matrix commutator in the open
chain and in the infinite chain. A single bond conservation identity
then gives the continuity equation after thermal completion.
-/

noncomputable section

open Kpz.Setting Kpz.Rows Kpz.Lax Kpz.Yangian Kpz.ThermalState Matrix
open scoped InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {q : One d}

/-- Spin density at site zero in the algebra of local observables. -/
def spinDensity (q : One d) : Loc d := ⟨qv q 0,mem_Loc_of_mem (qv_mem 0)⟩

/-- Current through the bond from site zero to site one. -/
def spinCurrent (η : Bond d) (q : One d) : Loc d := ⟨η.jv q 0,η.jv_mem_Loc 0⟩

theorem local_conservation (hc : η.Conserves q) :
    Complex.I • η.Kloc (spinDensity q) =
      translate (-1) (spinCurrent η q) - spinCurrent η q := by
  apply Subtype.ext
  change Complex.I • η.Kfun (qv q 0) = Sh (-1) (η.jv q 0) - η.jv q 0
  rw [η.Kfun_qv hc,η.Sh_jv,smul_smul,Complex.I_mul_I,neg_one_smul,neg_sub]
  simp

/-- In every open interval the infinite-chain current restricts to the
same central bond current used for the Yangian overlap. -/
theorem inBox_current (hc : η.Conserves q) (n : ℕ) :
    inBox n 0 (spinCurrent η q) = chainJ η q n := by
  have hb : (n+1) + 2 ≤ edges n + 1 := by unfold edges; omega
  have hp : inBox n 0 (spinCurrent η q) = padL d 0 (edges n+1) (n+1) 2 (η.jcur2 q) := by
    rw [← Bond.padL_shift 0 (-(n+1:ℤ)),padL_apply]
    change toMat (0-(n+1:ℤ)) (edges n+1) (emb 0 2 (η.jcur2 q)) = _
    rw [show 0 + -(n+1:ℤ) + ((n+1:ℕ):ℤ) = 0 by omega,sub_eq_add_neg]
  have hj : η.jcur2 q = -(Complex.I • (η.h * loc 0 q - loc 0 q * η.h)) := by
    have he := hc
    rw [Bond.Conserves,Matrix.mul_add, Matrix.add_mul] at he
    have h : η.h * loc 1 q - loc 1 q * η.h = -(η.h * loc 0 q - loc 0 q * η.h) := by
      rw [neg_sub,sub_eq_sub_iff_add_eq_add,add_comm (η.h * loc 1 q),he,add_comm]
    rw [Bond.jcur2,h,smul_neg]
  have hv : chainBond η (middle n) = padL d 0 (edges n+1) (n+1) 2 η.h := by
    unfold chainBond middle Bond.bondF
    rw [dite_eq_left (by constructor <;> omega),sub_zero,Int.toNat_natCast]
  rw [hp,hj,map_neg,map_smul,map_sub,padL_mul hb,padL_mul hb,
    padL_loc hb 0 0 (middle n).castSucc (by simp [middle]) q, chainJ,hv]

namespace GibbsLimit

variable {f : Yangian.One d} (G : GibbsLimit η β f)

/-- The static susceptibility in the infinite Gibbs state. -/
def susceptibility (q : One d) :=
  ∑' m : ℤ, (G.Q (spinDensity q) (translate m (spinDensity q))).re

/-- Spin conservation in the concrete thermal representation. -/
def charge (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    Charge G.equilibrium where
  q := G.form.embed (spinDensity q)
  j := G.form.embed (spinCurrent η q)
  spin := ⟨_,rfl⟩
  current := ⟨_,rfl⟩
  equation t := by
    change HasDerivAt (fun s => G.form.U s (G.form.embed (spinDensity q)))
      (G.form.T (-1) (G.form.U t (G.form.embed (spinCurrent η q))) - G.form.U t (G.form.embed (spinCurrent η q))) t
    rw [G.form.commute]
    have h := G.form.deriv (spinDensity q) t
    rw [← map_smul,local_conservation hc,map_sub,← G.form.T_embed,map_sub] at h
    exact h
  positive := by
    change 0 < ∑' m, (⟪G.form.embed (spinDensity q),G.form.T m (G.form.embed (spinDensity q))⟫_ℂ).re
    simpa only [G.form.T_embed,G.inner_embed,susceptibility] using hp

theorem charge_susceptibility (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    (G.charge q hc hp).correlation.χ = G.susceptibility q := by
  rw [Charge.susceptibility]
  change (∑' m, (⟪G.form.embed (spinDensity q),G.form.T m (G.form.embed (spinDensity q))⟫_ℂ).re) = _
  simp only [G.form.T_embed,G.inner_embed,susceptibility]

end GibbsLimit
end Kpz.ThermalTransport
