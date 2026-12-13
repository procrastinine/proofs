module

public import Squeezing.WeightedSpin
public import Squeezing.WeightedTorqueBounds
public import Squeezing.GraphEnergySharpTransport

@[expose] public section

/-!
# The weighted theorem for a stochastic easy-plane magnet
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T : Op N} {x s t b z C K : ℝ}

open Layer.Thermal GraphDynamics
open GraphEnergy.Sharp (strength limit rate)
variable {P : Mat N} {J Jz β c m M : ℝ}

def prefactor (J Jz β c M : ℝ) :=
  coefficient (constant J Jz β) M (limit J Jz β c) (strength J Jz β c)

theorem prefactor_pos (hJ : Jz < J) (hu : 0 < β*J/2) (hc : 0 < c) (hM : 0 ≤ M) :
    0 < prefactor J Jz β c M :=
  coefficient_pos (constant_nonneg _ _ _) hM (Sharp.limit_pos _ _ hu).le
    (Sharp.strength_pos hJ hu hc)

theorem fields_symmetric (W : Mat N) : (D W).toLinearMap.IsSymmetric := by
  have hi : (1:Op N).toLinearMap.IsSymmetric := fun _ _ => rfl
  exact hi.add (V_symmetric _ _ _)

theorem Controlled.mono {D : Op N} {H : ℝ}
    (h : Controlled T G D K) (hh : K ≤ H) : Controlled T G D H := by
  obtain ⟨ι,hi,F,hf,he⟩ := h.fields
  have hd (v) : 0 ≤ expval D v := by rw [←hf]; exact form_pos _ _
  refine ⟨h.nonneg.trans hh,h.torque,h.energy,⟨ι,hi,F,hf,fun v => (he v).trans ?_⟩,
    fun v => (h.double v).trans (mul_le_mul_of_nonneg_right hh (hd _))⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.nonneg hh 2) (hd _)

theorem bound_single {γ r : ℝ} (h : Regular P 0) (hc : 0 < c)
    (hj : Jz < J) (hm : Phase (β*J/2) m) (hγ : 0 < γ) (hβ : γ ≤ β) (hr : 1 ≤ r)
    (d : Frame σ L) (hM : 0 ≤ M)
    (he : rms σ (mismatch L (((-γ:ℝ):ℂ) • xxz 0 J Jz P) (N*pressure (β*J/2) m)) ≤
      M*r)
    (hD : ∀ z, |z| ≤ strength J Jz β c →
      Capped (((-γ:ℝ):ℂ) • xxz 0 J Jz P + (z:ℂ) • D (P-uniform N))
        (N*pressure (β*J/2) m + limit J Jz β c * r))
    (ht : T.toLinearMap.IsSymmetric)
    (h₁ : let W := P-uniform N
          let G := ((-γ:ℝ):ℂ) • xxz 0 J Jz P
          let K := constant J Jz γ
          0 ≤ K ∧ ‖T‖ ≤ K*N ∧
            (∀ v : Space N, (∑ i, ‖comm T (fields W i) v‖^2) ≤ K^2*expval (D W) v) ∧
            (∀ v : Space N, |expval (comm T (comm T G)) v| ≤ K*expval (D W) v))
    (h₂ : ∀ z, |z| ≤ strength J Jz β c →
      Capped (((-γ:ℝ):ℂ) • xxz 0 J Jz P + (z:ℂ) • T)
        (N*pressure (β*J/2) m + limit J Jz β c * r)) :
    rms σ T ≤ prefactor J Jz β c M * r := by
  let W := P-uniform N
  obtain ⟨hK,_,hf,hd⟩ := h₁
  have hs := Sharp.strength_pos hj hm.positive hc
  have hh : Controlled T (((-γ:ℝ):ℂ) • xxz 0 J Jz P) (D W) (constant J Jz γ) :=
    ⟨hK,ht,scalar_symmetric (ferro_symm _ _ _) (-γ),⟨_,inferInstance,fields W,
      fun v => (expval_D (h.symm.sub (uniform_symm N)) v).symm,hf⟩,fun v => (abs_le.mp (hd v)).2⟩
  have hu : constant J Jz γ ≤ constant J Jz β := by
    unfold constant curvature
    rw [abs_of_pos hγ,abs_of_pos (hγ.trans_le hβ)]
    gcongr
  exact estimate d (hh.mono hu) (fields_symmetric W) hM (Sharp.limit_pos _ _ hm.positive).le
    hs hr he
    (h₂ _ (abs_of_pos hs).le) (h₂ _ (by rw [abs_neg];exact (abs_of_pos hs).le))
    (hD _ (abs_of_pos hs).le)

theorem graph_bound (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (d : Frame σ L) (hM : 0 ≤ M)
    (he : rms σ (mismatch L (((-β:ℝ):ℂ) • xxz 0 J Jz P) (N*pressure (β*J/2) m)) ≤
      M*rate P) :
    let B := xxz 0 J Jz (P-uniform N)
    rms σ (torque B (jx N)) ≤ prefactor J Jz β c M * rate P ∧
    rms σ (torque B (jy N)) ≤ prefactor J Jz β c M * rate P := by
  have hx : (jx N).toLinearMap.IsSymmetric := fun _ _ => jx_symmetric _ _
  have hD (z) (hz' : |z| ≤ strength J Jz β c) := Sharp.capped_fields h hg hc hz hj hβ hm hn hz'
  exact ⟨bound_single h hc hj hm hβ le_rfl (Sharp.rate_one hn P) d hM he hD
    (torque_symmetric (ferro_symm _ _ _) hx) (bounds_x hn h _ _ _)
    (fun _ ha => Sharp.capped_x h hg hc hz hj hβ hm hn ha),
    bound_single h hc hj hm hβ le_rfl (Sharp.rate_one hn P) d hM he hD
    (torque_symmetric (ferro_symm _ _ _) (GraphCost.conjugate_symmetric _)) (bounds_y hn h _ _ _)
    (fun _ ha => Sharp.capped_y h hg hc hz hj hβ hm hn ha)⟩

end Squeezing.WeightedTorque
