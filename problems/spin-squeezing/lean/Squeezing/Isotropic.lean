module

public import Squeezing.Frozen
public import Squeezing.ProductFloor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-! Any SU(2)-invariant autonomous Hamiltonian preserves the standard
quantum limit for uniform spin measurements from arbitrary product inputs. -/
noncomputable section
namespace Squeezing.Isotropic
open ChainOperators Conjecture Protection Filter Topology

theorem exchange_product_bound {N : ℕ} {I : Type*} [Fintype I] (l r : I → Fin N)
    (J : I → ℝ) (t q : ℝ) (ψ : Space N) (hp : IsProduct ψ)
    (hw : squeezeWitness (schrodinger (HybridQuench.exchange l r J) t ψ) q) : 1≤q :=
  ProductFloor.isProduct_no_gain hp ((Frozen.exchange_witness_iff l r J t q ψ).mp hw)

/-- No temperature, range, gap, or thermalization input is needed.
This negates the same scalable-quench conclusion used for the positive model. -/
theorem no_scalable_quench (f : Family) (β : ℝ)
    (hx : ∀ k, Commute (f.H k) (jx (f.sites k)))
    (hy : ∀ k, Commute (f.H k) (jy (f.sites k)))
    (hz : chargeInvariant f) : ¬ scalableQuench f β := by
  rintro ⟨ψ,t,C,K,ν,b,_,_,hν,_,hp,_,hw⟩
  have hg : Tendsto (fun k => (f.sites k:ℝ)^ν) atTop atTop :=
    (tendsto_rpow_atTop hν).comp (tendsto_natCast_atTop_atTop.comp f.growing)
  have hzero : Tendsto (fun k => C/(f.sites k:ℝ)^ν) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using! (tendsto_inv_atTop_zero.comp hg).const_mul C
  obtain ⟨k,hk,hlt⟩ := (hw.and (hzero.eventually_lt_const (by norm_num : (0:ℝ)<1))).exists
  exact (not_le_of_gt hlt) (ProductFloor.isProduct_no_gain (hp k).1
    ((Frozen.witness_iff _ (f.hermitian k) (hx k) (hy k) (hz k) _ _ _).mp hk.2.2))
end Squeezing.Isotropic
