module

public import Squeezing.ChargeLimitAxis

@[expose] public section

/-!
# A spin axis normal to the actual mean after an arbitrary evolution
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open DiffuseSpin (product_density detector detector_sq detector_pos detector_plane)
variable {a c y r w : ℝ}

theorem turn_charge (N : ℕ) (t : ℝ) : Commute (rot t) (jz N) := by
  apply ContinuousLinearMap.ext
  intro w
  apply PiLp.ext
  intro x
  simp only [mul_apply_eq_comp,rot,jz,diagonal_apply]
  ring

theorem readout_turn (σ : Op N) (t u v w : ℝ) :
    let a := Real.cos t*u-Real.sin t*v
    let b := Real.sin t*u+Real.cos t*v
    mean (evolve (rot t) σ) (spin a b w) = mean σ (spin u v w) ∧
      Mixed.noise (evolve (rot t) σ) (spin a b w) = Mixed.noise σ (spin u v w) := by
  intro a b
  have hh : spin a b w * (rot t : Op N) = rot t * spin u v w := by
    apply ContinuousLinearMap.ext
    intro x
    exact spin_rotate t u v w x
  have hs : (spin a b w)^2 * (rot t : Op N) = rot t * (spin u v w)^2 := by
    rw [sq,sq,mul_assoc,hh,←mul_assoc,hh,mul_assoc]
  exact ⟨rotated_readout σ t hh,by rw [Mixed.noise,Mixed.noise,rotated_readout σ t hh,
    rotated_readout σ t hs]⟩

theorem rotate_data (σ : Op N) (t : ℝ) :
    let η := evolve (rot t) σ
    let x := mean σ (jx N)
    let y := mean σ (jy N)
    mean η (jx N) = Real.cos t*x - Real.sin t*y ∧
      mean η (jy N) = Real.sin t*x + Real.cos t*y ∧
      mean η (jz N) = mean σ (jz N) := by
  intro η x y
  refine ⟨?_,?_,rotated_readout σ t (turn_charge N t).symm.eq⟩
  · rw [show η = evolve (rot t) σ from rfl,rotated_readout σ t (rotates_x _ _),mean_spin,transverse_mean]
    unfold x y
    ring
  change mean (evolve (rot t) σ) (transverse N 1 0) = _
  rw [rotated_readout σ t (rotates_plane _ _ _ _),mean_spin,transverse_mean]
  unfold x y
  ring

theorem turn_witness (hw : Witness σ q) (t : ℝ) : Witness (evolve (rot t) σ) q := by
  obtain ⟨hx,hy,hz⟩ := rotate_data σ t
  let x := mean σ (jx N)
  let y := mean σ (jy N)
  let z := mean σ (jz N)
  let c := Real.cos t
  let s := Real.sin t
  obtain ⟨hp,u,v,w,he,ho,hb⟩ := hw
  have hs : s^2+c^2 = 1 := Real.sin_sq_add_cos_sq t
  have hm : (c*x-s*y)^2+(s*x+c*y)^2+z^2=x^2+y^2+z^2 := by
    linear_combination (x^2+y^2)*hs
  change u*x+v*y+w*z=0 at ho
  unfold Witness
  dsimp only
  rw [hx,hy,hz,hm]
  refine ⟨hp,c*u-s*v,s*u+c*v,w,?_,?_,?_⟩
  · linear_combination he + (u^2+v^2)*hs
  · change (c*u-s*v)*(c*x-s*y)+(s*u+c*v)*(s*x+c*y)+w*z=0
    linear_combination ho + (u*x+v*y)*hs
  change (N:ℝ)*Mixed.noise (evolve (rot t) σ) (spin (c*u-s*v) (s*u+c*v) w) ≤ _
  rw [(readout_turn σ t u v w).2]
  exact hb

theorem align_y (σ : Op N) : ∃ t, mean (evolve (rot t) σ) (jy N) = 0 := by
  let f (t : ℝ) := Real.sin t*mean σ (jx N) + Real.cos t*mean σ (jy N)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f Real.pi = -f 0 := by simp [f]
  have hh : ∃ t, f t = 0 := by
    rcases le_total (f 0) 0 with h|h
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc Real.pi_pos.le hc.continuousOn
        (show 0 ∈ Set.Icc (f 0) (f Real.pi) from ⟨h,by rw [he]; linarith⟩)
      exact ⟨t,ht⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
      (show 0 ∈ Set.Icc (f Real.pi) (f 0) from ⟨by rw [he]; linarith,h⟩)
    exact ⟨t,ht⟩
  obtain ⟨t,ht⟩ := hh
  exact ⟨t,(rotate_data σ t).2.1.trans ht⟩


theorem centered_unitary (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 ≤ p) (hb : p ≤ 1) (hn : 2 ≤ N)
    (hy : mean (evolve U (Mixed.state N p 0)) (jy N) = 0) :
    Centered (evolve U (Mixed.state N p 0)) := by
  have hd := product_density N hp hb
  have hh (A : Op N) (hc : Commute U A) :
      mean (evolve U (Mixed.state N p 0)) A = mean (Mixed.state N p 0) A := by
    rw [mean_dual,mul_assoc,hc.symm.eq,←mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul]
  refine ⟨by omega,after_positive hd.positive _,after_trace hd.trace hu,hy,?_,?_⟩
  · rw [hh _ hz]
    obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
    exact Mixed.mean_z _ _
  rw [hh _ (hz.pow_right 2),←PathQuench.transverse_z,DiffuseSpin.initial_noise hn hp hb]
  ring

theorem align (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 ≤ p) (hb : p ≤ 1) (hn : 2 ≤ N) :
    ∃ V : Op N, V ∈ unitary (Op N) ∧ Commute V (jz N) ∧
      Centered (evolve V (Mixed.state N p 0)) ∧
      ∀ q, Witness (evolve U (Mixed.state N p 0)) q →
        Witness (evolve V (Mixed.state N p 0)) q := by
  obtain ⟨t,ht⟩ := align_y (evolve U (Mixed.state N p 0))
  have hv := (unitary (Op N)).mul_mem (turn N t) hu
  have hc := (turn_charge N t).mul_left hz
  refine ⟨rot t * U,hv,hc,centered_unitary hv hc hp hb hn ?_,?_⟩
  · rw [evolve_product,ht]
  intro q hw
  rw [evolve_product]
  exact turn_witness hw t

end Squeezing.ChargeLimit
