import Kpz.ThermalTransport.OutsideLag

/-!
# Current bands in an arbitrary finite interval

A band that fits in the interval can be padded into a larger box or
cut back to its original size. Its free-chain norm is bounded by a
constant times the square root of its length, uniformly in momentum.
-/

noncomputable section
open Matrix Finset Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n m a c L : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {q : One d}

theorem lag_sum_range {E : Type*} [AddCommMonoid E] (f : ℤ → E) (L : ℕ) :
    ∑ x ∈ lagInterval L, f x = ∑ i ∈ range (2*L+1), f (-(L:ℤ)+i) := by
  symm
  refine Finset.sum_bij (fun i _ => -(L:ℤ)+i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [lagInterval,mem_Icc]
    rw [mem_range] at hi
    omega
  · intro i hi j hj he
    omega
  · intro y hy
    simp only [lagInterval,mem_Icc] at hy
    exact ⟨(y+L).toNat,mem_range.mpr (by omega),by omega⟩

theorem lag_card (L : ℕ) : (lagInterval L).card = 2*L+1 := by
  simpa using lag_sum_range (fun _ => 1 : ℤ → ℕ) L

def bandAt (Z : Obs d 2) (k : ℝ) (L c n : ℕ) : Obs d n :=
  ∑ x ∈ lagInterval L, ph k x • padL d 0 n ((c:ℤ)+x).toNat 2 Z

theorem bandAt_pad (Z : Obs d 2) (k : ℝ) (hl : L ≤ c) (hr : c+L+2 ≤ m) (ha : a+m ≤ n) :
    padL d 0 n a m (bandAt Z k L c m) = bandAt Z k L (a+c) n := by
  rw [bandAt,bandAt,map_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [lagInterval,mem_Icc] at hx
  rw [map_smul,pad_nested ha (by omega),show a+((c:ℤ)+x).toNat =
    (((a+c:ℕ):ℤ)+x).toNat by omega]

theorem bandAt_op (Z : Obs d 2) (k : ℝ) (_hl : L ≤ c) (hr : c+L+2 ≤ n) :
    ‖bandAt Z k L c n‖ ≤ (2*(L:ℝ)+1) * ‖Z‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ lagInterval L, ‖Z‖ := by
      refine sum_le_sum fun x hx => ?_
      simp only [lagInterval,mem_Icc] at hx
      rw [norm_smul,norm_ph,one_mul]
      exact Experiment.norm_padL_le (by omega) _ _
    _ = _ := by rw [sum_const,nsmul_eq_mul,lag_card]; push_cast; rfl

namespace GibbsLimit

variable (g : GibbsLimit η β)

theorem interior_single (q : One d) (ha : a+2 ≤ n+1) :
    g.interior n (padL d 0 (n+1) a 2 (g.testBond q)) =
      g.form.T a (g.normalizedCurrent q) := by
  rw [testBond,map_smul,map_smul,normalizedCurrent,map_smul,g.form.T_embed]
  congr 1
  apply congrArg g.form.embed
  apply Subtype.ext
  change emb 0 (n+1) (padL d 0 (n+1) a 2 (η.jcur2 q)) = Sh a (η.jv q 0)
  rw [padL_apply,emb_eq_of_mem (HL_mono (Iv_subset (by omega) (by omega))
    (emb_mem _ _)),η.Sh_jv,zero_add]
  rfl

theorem interior_band (q : One d) (k : ℝ) (hl : L ≤ c) (hr : c+L+2 ≤ n+1) :
    g.interior n (bandAt (g.testBond q) k L c (n+1)) =
      ph k (-(L:ℤ)) • g.form.T (c-(L:ℤ))
        (g.equilibrium.wave (g.normalizedCurrent q) k (2*L+1)) := by
  rw [bandAt,map_sum,lag_sum_range,Equilibrium.wave,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [map_smul,g.interior_single q (by omega),map_smul,smul_smul,ph_add,
    show (((c:ℤ)+(-(L:ℤ)+i)).toNat:ℤ) = (c-(L:ℤ))+i by omega]
  exact congrArg (fun x => (ph k (-(L:ℤ))*ph k i) • x) (g.form.T_add _ _ _).symm

def bandConstant (q : One d) :=
  correctionBound η (β/2)^4 * (g.packetFactor 1 * ‖boxMatrix 1 (g.testCurrent q)‖)

theorem bandConstant_nonneg (q : One d) : 0 ≤ g.bandConstant q :=
  mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem free_band {α : Type} [Fintype α] [DecidableEq α] {R : Gate α d}
    (hsym : CurrentSymmetry η q R) (k : ℝ)
    (hl : L ≤ c) (hr : c+L+2 ≤ n+1) :
    freeNorm η β (bandAt (g.testBond q) k L c (n+1)) ≤
      g.bandConstant q * Real.sqrt (2*(L:ℝ)+1) := by
  have hz : gibbs (η.HZ 0 (n+1)) β (bandAt (g.testBond q) k L c (n+1)) = 0 := by
    rw [bandAt,gibbs_sum]
    refine sum_eq_zero fun x hx => ?_
    simp only [lagInterval,mem_Icc] at hx
    rw [gibbs_smul,← freeState_eval,g.testBond_zero hsym (by omega) (RotationInvariant.free η R β _),
      mul_zero]
  have hb := g.deviation_le_interior (bandAt (g.testBond q) k L c (n+1))
  rw [← freeNorm_center,Kpz.ThermalState.centered,hz,zero_smul,sub_zero,
    g.interior_band _ _ hl hr,norm_smul,norm_ph,one_mul,LinearIsometry.norm_map,
    g.equilibrium.wave_norm] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (g.current_packet _ _ _) (Real.sqrt_nonneg _)) (by positivity)).trans_eq ?_)
  unfold bandConstant
  push_cast
  ring

end GibbsLimit
end Kpz.ThermalTransport
