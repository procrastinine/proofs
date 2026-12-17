import Kpz.ThermalVertex.Uniform

/-!
# Finite-temperature response from uniform scattering estimates

The packet norm, summability and local current estimates all use the
same marked renewal law. The constants below are fixed before the
rapidity multiplier and the auxiliary size are chosen.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalCurrent.ScalarBlock
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace

namespace Kpz.ThermalVertex

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B D k χ β σ : ℝ} {v y : Fin N → ℝ} {η : Bond d} {h : Two d}
    {g : GibbsLimit η β} {C : g.PhysicalCut (V.act v)}

structure Costs (B : ℝ) (η : Bond d) (q : One d) (L : Law) (χ : ℝ) (J : ℂ)
    (D : ℝ) : Prop where
  positive : 0 < D
  gap : 2*B/L.w 0 ≤ D
  mass : (B+1)*massCost L ≤ D
  tail : L.c*((B+1)*tailCost L) ≤ D
  early : phaseCost η q L / χ ≤ D
  main : localCost B L χ (phaseCost η q L) (markCost η q L) J ≤ D

theorem costs (B : ℝ) (η : Bond d) (q : One d) (L : Law) (χ : ℝ) (J : ℂ) :
    ∃ D, Costs B η q L χ J D := by
  let p := phaseCost η q L
  let m := markCost η q L
  let D := max 1 (max (2*B/L.w 0) (max ((B+1)*massCost L)
    (max (L.c*((B+1)*tailCost L)) (max (p/χ) (localCost B L χ p m J)))))
  refine ⟨D,⟨zero_lt_one.trans_le (le_max_left _ _),?_,?_,?_,?_,?_⟩⟩
  all_goals simp [D,p,m,le_max_iff]

def packetCost (B : ℝ) (L : Law) (D χ Λ : ℝ) :=
  Real.sqrt (2 * (B ^ 2 / χ) * (L.widthMoment 1 + D * Λ^2 * L.c⁻¹)) + 1

theorem packetCost_pos (B : ℝ) (L : Law) (D χ Λ : ℝ) :
    0 < packetCost B L D χ Λ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos

namespace Good

variable (H : Good V v A R s Λ B) (X : SpinInput η V v A R)

include H X in
theorem defect {l x : ℝ} (hx : 2 * SpinInput.variance A v * x ≤
    (l * vertexCost R (A.act v))^2) :
    (Λ*s)^2 * x ≤ B * l^2 := by
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num) X.positive : 0 < 2 * SpinInput.variance A v)
  calc
    _ = (Λ*s)^2 * (2 * SpinInput.variance A v * x) := by ring
    _ ≤ (Λ*s)^2 * (l * vertexCost R (A.act v))^2 :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = (Λ*s)^2 * vertexCost R (A.act v)^2 * l^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right H.loss (sq_nonneg _)).trans_eq (by ring)

variable [Nonempty α]

include H X in
theorem gap (β : ℝ) (L : Law) (hd : 2*B/L.w 0 ≤ D) :
    Gap L (through η β R (A.act v)) ((Λ*s)^2) D := by
  obtain ⟨z,hz,hg⟩ := H.singleton
  have he : through η β R (A.act v) 0 = z := transmission_single η β hz X.nonzero
  have hh : ‖z‖ ≤ 1 := he ▸ X.through_bound β 0
  have hn : 0 ≤ 1 - ‖z‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hh)
  rw [Gap,he]
  calc
    _ ≤ 2 * (B * (Λ*s)^2 * (1 - ‖z‖^2)) := le_mul_of_one_le_right (by norm_num) hg
    _ = 2*B * ((Λ*s)^2 * (1 - ‖z‖^2)) := by ring
    _ ≤ D * L.w 0 * ((Λ*s)^2 * (1 - ‖z‖^2)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (L.wpos 0)).mp hd) (by positivity)
    _ = _ := by ring

include X in
theorem early (L : Law) (hp : 0 < χ) :
    ‖η.jcur2 (V.act v)‖ * vertexCost R (A.act v) / χ * L.widthMoment 2 ≤
      phaseCost η (V.act v) L / χ := by
  have hw := ThermalCurrent.moment_nonneg L 2
  rw [phaseCost,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (vertex_cost_le (rotates_act X.rot v)) (norm_nonneg _)) hw) hp.le


include H X in
theorem response (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0)
    (ht : Test V h σ (V.act y)) (hp : 0 < g.susceptibility (V.act v))
    (T : Scale (Z η β))
    (hd : Costs B η (V.act v) (law η β T) (g.susceptibility (V.act v))
      (ThermalCurrent.weight η (V.act v) σ β) D)
    (hΛ : 1 ≤ Λ) (hl : Λ^2 ≤ s) (hk : |k| * (s:ℝ)^2 ≤ 1/Λ^2)
    (hf : Fresh η β R) (hC : Realizes R (A.act v) C) :
    let q := V.act v
    let χ := g.susceptibility q
    let L := law η β T
    (∀ W, ‖g.equilibrium.packet k W C.b‖ ≤ packetCost B L D χ Λ * s^2) ∧
      Summable (fun m => ⟪g.normalizedCurrent q,g.form.T m C.b⟫_ℂ) ∧
      Nonempty (BlockResponse (ThermalCurrent.weight η q σ β)
        (g.equilibrium.phi (g.normalizedCurrent q) C.b k 0)
        s Λ (L.c⁻¹/χ * B⁻¹) D) := by
  have hs : 1 ≤ (s:ℝ) := (one_le_pow₀ hΛ).trans hl
  have hw : 0 < (Λ*s)^2 := by positivity
  have hk' : |k| * (Λ*s)^2 ≤ 1 := by
    rw [mul_pow,mul_left_comm,mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hΛ))).mp hk
  have hg := H.gap X β _ hd.gap
  obtain ⟨hj,hj'⟩ := X.observed_current hC hf hp T hg hw hd.positive k
  refine ⟨?_,hj,?_⟩
  · intro W
    have he' := X.observed_packet hC hf hp T hg hw hd.positive k W
    unfold packetCost
    rw [add_mul,one_mul]
    exact le_add_of_le_of_nonneg (FamilySize.packet_size _ hs hd.positive hp
      (norm_nonneg _) H.spin he') (sq_nonneg _)
  obtain ⟨a,b,E,hl',hu,he',hsw⟩ := H.pair
  have ht' := current_factor he hi hy ht v g hp T k X.rot hsw
  obtain ⟨a',ha,h₀,hb⟩ := local_estimates hΛ hl hk' hp (phaseCost_nonneg ..)
    (markCost_nonneg ..) H.bound hd.main hl' hu he' ht'
  exact ScalarBlock.response hΛ hl hd.positive hk' (X.through_bound β) hg
    (X.piece_bound β) (X.solves β T hg)
    (fun j => H.defect X (X.through_loss β j))
    (fun j n hn => H.defect X (X.piece_loss β j n hn))
    hd.mass hd.tail ha h₀ hb
    (hj'.trans ((early X _ hp).trans hd.early))

end Good
end Kpz.ThermalVertex
