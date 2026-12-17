import Kpz.ThermalTransport.StackLimit
import Kpz.Rows.Stack

/-!
# Transport tested by a stack in a single finite Gibbs state

The finite criterion uses a current summed over a prescribed set of
bonds and a test supported on a shorter interval. There is only one
Gibbs state, on the same chain as the stack, for the covariance and
the norm of the test.
-/

noncomputable section
open Matrix Filter Kpz.Setting Kpz.Rows Kpz.Lax Kpz.Yangian Kpz.ThermalState Kpz.CurrentBound
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport
open Auxiliary

variable {d J : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d} {q : One d}

def band (Z : Obs d 2) (k : ℝ) (H j : ℕ) : Obs d (edges j+1) :=
  ∑ m ∈ lagInterval H, ph k m • padL d 0 (edges j+1) ((j:ℤ)+1+m).toNat 2 Z

namespace GibbsLimit

def testBond (G : GibbsLimit η β) (q : One d) : Obs d 2 :=
  (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) • η.jcur2 q

def testBand (G : GibbsLimit η β) (q : One d) (k : ℝ) (H : ℕ) : Loc d :=
  ∑ m ∈ lagInterval H, ph k m • translate m (G.testCurrent q)

theorem inBox_testBond (G : GibbsLimit η β) (q : One d) (j : ℕ) (m : ℤ)
    (hm : 0 ≤ (j:ℤ)+1+m) :
    inBox j 0 (translate m (G.testCurrent q)) =
      padL d 0 (edges j+1) ((j:ℤ)+1+m).toNat 2 (G.testBond q) := by
  rw [← Bond.padL_shift 0 (-(j+1:ℤ)),padL_apply,
    show 0 + -(j+1:ℤ) + (((j:ℤ)+1+m).toNat:ℤ) = m by omega,
    testCurrent,map_smul]
  simp only [inBox,Submodule.coe_smul_of_tower,toMat_smul,testBond,emb_smul]
  change _ • toMat _ _ (Sh m (η.jv q 0)) = _
  rw [η.Sh_jv,zero_add,zero_sub]
  rfl

theorem inBox_testBand (G : GibbsLimit η β) (q : One d) (k : ℝ) (H j : ℕ)
    (hj : H ≤ j) :
    inBox j 0 (G.testBand q k H) = band (G.testBond q) k H j := by
  rw [testBand,inBox_zero,map_sum,band]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [lagInterval,Finset.mem_Icc] at hm
  rw [map_smul,← inBox_zero,G.inBox_testBond q j m (by omega)]

theorem testBand_embed (G : GibbsLimit η β) (q : One d) (k : ℝ) (H : ℕ) :
    G.form.embed (G.testBand q k H) =
      ∑ m ∈ lagInterval H, ph k m • G.form.T m (G.normalizedCurrent q) := by
  simp only [testBand,map_sum,map_smul,← G.form.T_embed,G.testCurrent_embed]

namespace PhysicalCut

variable {C : ℕ → G.PhysicalCut q}

theorem window_stack_limit (C : ℕ → G.PhysicalCut q) (T : Train η R) (s : ℕ)
    (h : ∀ a, Tendsto (fun j => G.form.embed (finiteSweep R a j)) atTop
      (𝓝 ((C s).T (G.form.embed a))))
    (n : ℕ) (v : Loc d) (k : ℝ) (H : ℕ) :
    Tendsto (fun j => (J:ℂ)⁻¹ * covariance (chainH η j) (inBox j 0 (testWave v k J))
      ((R.pow n).TcU (band (G.testBond q) k H j)) β) atTop
      (𝓝 (G.restrictedWindow v (((C s).T^n) (G.normalizedCurrent q)) k J H)) := by
  have h₁ := (((C s).row h).stack_covariance T (testWave v k J)
    (G.testBand q k H) n).const_mul (J:ℂ)⁻¹
  change Tendsto _ _ (𝓝 ((J:ℂ)⁻¹ * ⟪_,((C s).T^n) (G.form.embed (G.testBand q k H))⟫_ℂ)) at h₁
  rw [G.testWave_embed,G.testBand_embed,map_sum,inner_sum] at h₁
  simp only [map_smul,← spatial_pow,inner_smul_right] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_ge_atTop H] with j hj
  rw [G.inBox_testBand _ _ _ _ hj,Gate.TcU_pow]

/-- A pointwise finite-chain estimate for a particular stack. -/
def StackEstimate (G : GibbsLimit η β) (q : One d) (R : Gate α d)
    (v : Loc d) (k : ℝ) (J H n : ℕ) (F δ : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop,
    let X := inBox j 0 (testWave v k J)
    let Z := band (G.testBond q) k H j
    ‖covariance (chainH η j) X ((R.pow n).TcU Z) β‖ ≤
      F * deviation (chainH η j) β X + J * δ

theorem StackEstimate.window {v : Loc d} {k F δ : ℝ} {H n : ℕ}
    (hb : StackEstimate G q R v k J H n F δ) (T : Train η R) (s : ℕ)
    (h : ∀ a, Tendsto (fun j => G.form.embed (finiteSweep R a j)) atTop
      (𝓝 ((C s).T (G.form.embed a)))) (hJ : 0 < J) :
    ‖G.restrictedWindow v (((C s).T^n) (G.normalizedCurrent q)) k J H‖ ≤
      F * ‖G.equilibrium.wave (G.form.embed v) k J‖ / J + δ := by
  have h₁ := ((((G.deviation_limit (testWave v k J)).const_mul F).div_const
    (J:ℝ)).add_const δ)
  rw [G.testWave_embed] at h₁
  refine le_of_tendsto_of_tendsto (window_stack_limit C T s h n v k H).norm h₁ ?_
  filter_upwards [hb] with j hj
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hj (Nat.cast_nonneg _)).trans_eq (by
    have hj' : 0 < (J:ℝ) := by exact_mod_cast hJ
    rw [add_div,mul_div_cancel_left₀ _ hj'.ne'])

end PhysicalCut
end GibbsLimit
end Kpz.ThermalTransport
