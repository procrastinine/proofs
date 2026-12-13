module

public import Squeezing.ProductEnergyCharge
public import Squeezing.Axial

@[expose] public section

/-!
# Mixed-state comparison of both measured spin components

A rotationally invariant interaction may be present in the reference
Hamiltonian. An exponential moment for its perturbation above the
inverse temperature and one positive exponential moment for each
charged torque give a linear-in-time action bound in the actual
preparation.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture TowerIdentity Mixed Ward Velocity GibbsSymmetry
open GraphCost
open Complex (I)

variable {N : ℕ} {σ η A K T H : Op N} {β l M C r W a t : ℝ}

def raising (N : ℕ) := jx N + I • jy N
def lowering (N : ℕ) := jx N - I • jy N

theorem raising_charged (N : ℕ) : Charged (jz N) (raising N) 1 := by
  rw [Charged,Complex.ofReal_one,one_smul]
  exact (Axial.spin_ladder N).raise

theorem lowering_charged (N : ℕ) : Charged (jz N) (lowering N) (-1) := by
  have he : star (raising N) = lowering N := by
    have hx : star (jx N) = jx N :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jx_symmetric
    have hy : star (jy N) = jy N :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (conjugate_symmetric N)
    rw [raising,lowering,star_add (jx N) (I • jy N),star_smul,hx,hy,Complex.star_def,
      Complex.conj_I,neg_smul I (jy N),sub_eq_add_neg]
  rw [←he]
  exact (raising_charged N).adjoint (axial_symmetric N)

def difference (H K : Op N) (t : ℝ) : Op N →ₗ[ℂ] Op N where
  toFun Z := translate H Z t - translate K Z t
  map_add' X Y := by rw [GraphEnergy.rotate_add,GraphEnergy.rotate_add,add_sub_add_comm]
  map_smul' z X := by rw [translate_smul,translate_smul,scalar_sub]; rfl

theorem combine (hσ : 0 ≤ σ)
    (hp : rms σ (difference H K t (raising N)) ≤ C)
    (hm : rms σ (difference H K t (lowering N)) ≤ C) :
    rms σ (difference H K t (jx N)) ≤ C ∧ rms σ (difference H K t (jy N)) ≤ C := by
  have hx : jx N = (1/2:ℂ) • (raising N+lowering N) := by unfold raising lowering; module
  have hy : jy N = (-I/2:ℂ) • (raising N-lowering N) := by
    rw [raising,lowering,show jx N + I • jy N - (jx N - I • jy N) =
      I • jy N + I • jy N by abel,smul_add,smul_smul,
      show -I/2*I = 1/2 by rw [div_mul_eq_mul_div,neg_mul,Complex.I_mul_I,neg_neg]]
    module
  constructor
  · rw [hx,map_smul,map_add,rms,prepared_smul hσ]
    have h := (prepared_add hσ).trans (add_le_add hp hm)
    norm_num
    linarith only [h]
  rw [hy,map_smul,map_sub,rms,prepared_smul hσ]
  have h := (prepared_sub hσ).trans (add_le_add hp hm)
  norm_num
  linarith only [h]

theorem invariant_comm {L : Op N} (h : Commute K L) (B : Op N) :
    comm (K+B) L = comm B L := by
  change (K+B)*L-L*(K+B) = B*L-L*B
  rw [add_mul,mul_add,h.eq,add_sub_add_left_eq_sub]

theorem Frame.spin (d : Frame η A) (h : Agree (jz N) σ η) (hσ : 0 ≤ σ)
    (hK : K.toLinearMap.IsSymmetric) (hT : T.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hy : Commute K (jy N)) (hz : Commute K (jz N))
    (ht : Commute T (jz N)) (hβ : 0 ≤ β) (hl : β < l)
    (hm : Exponential (Pointer.base (K+ideal N a) β) T l M)
    (h₀ : D₂ η A (gibbsLog (K+ideal N a) β) ≤ C) (hr : 0 < r)
    (hp : Exponential (Pointer.base (K+ideal N a) β) (comm T (raising N)) r W)
    (hd : Exponential (Pointer.base (K+ideal N a) β) (comm T (lowering N)) r W) (t : ℝ) :
    rms σ (translate (K+ideal N a+T) (jx N) t - translate (ideal N a) (jx N) t) ≤
      torqueBound β l M C r W * |t| ∧
    rms σ (translate (K+ideal N a+T) (jy N) t - translate (ideal N a) (jy N) t) ≤
      torqueBound β l M C r W * |t| := by
  have hH : (K+ideal N a).toLinearMap.IsSymmetric := hK.add (ideal_symmetric N a)
  have hq := hz.add_left (ideal_charge N a)
  have hu := (HybridQuench.commute_scalar hy.symm I).symm
  exact combine (H:=K+ideal N a+T) (K:=ideal N a) (t:=t) hσ
    (d.charged h hσ hH hT hq ht (raising_charged N) (invariant_comm (hx.add_right hu) _)
      hβ hl hm h₀ hr hp t)
    (d.charged h hσ hH hT hq ht (lowering_charged N) (invariant_comm (hx.sub_right hu) _)
      hβ hl hm h₀ hr hd t)

end Squeezing.ProductEnergy
