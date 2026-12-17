import Kpz.ThermalTransport.Cutoff

/-!
# A summable bound outside the interaction region

A bound in norm for local approximants yields a summable bound for
correlations with the exact swept operator. It is uniform in the
internal structure of the local test on the opposite side.
-/

noncomputable section
open Filter Real Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport

variable {d P U V r B n s : ℕ} [NeZero d] {η : Bond d} {β M K : ℝ}
    {G : GibbsLimit η β} {q : One d} {S : Set (Loc d)}

def testWave (v : Loc d) (k : ℝ) (R : ℕ) : Loc d :=
  ∑ j ∈ Finset.range R, ph k j • translate j v

theorem testWave_supported {v : Loc d} (hv : Supported v r) (k : ℝ) (R : ℕ) :
    Supported (testWave v k R) (r+R) := by
  unfold Supported testWave
  rw [Submodule.coe_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h := Finset.mem_range.mp hj
  exact Submodule.smul_mem _ _ (HL_mono (Iv_subset (by omega)
    (by push_cast; omega)) (Sh_mem_HL hv j))

namespace GibbsLimit

theorem testWave_embed (G : GibbsLimit η β) (v : Loc d) (k : ℝ) (R : ℕ) :
    G.form.embed (testWave v k R) = G.equilibrium.wave (G.form.embed v) k R := by
  simp only [testWave,map_sum,map_smul,← G.form.T_embed]
  rfl

/-- For each large scale V an approximant uses the same number of
sweeps and longer buffers. -/
def Localized (G : GibbsLimit η β) (K : ℝ) (P U B : ℕ) (M : ℝ) (y : G.form.H) : Prop :=
  ∀ V : ℕ, U^8 ≤ V → ∃ w : Loc d, Test (1+B*bufferLength K P 11 V) M w ∧
    ‖y-G.form.embed w‖ ≤ ((V:ℝ)^3)⁻¹

theorem PhysicalCut.localize_power {C : ℕ → G.PhysicalCut q} (hU : 1 ≤ U)
    (hs : 1 ≤ s) (hn : 1 ≤ n) (hb : n*s^2 ≤ U^3)
    (h : ∀ V : ℕ, U ≤ V →
      StepBounds C S M (((V:ℝ)^4)⁻¹) (bufferLength K P 11 V) V)
    (hv : Test 1 M (G.testCurrent q)) (hvS : G.testCurrent q ∈ S) :
    G.Localized K P U (n*s^2) M (((C s).T^n) (G.normalizedCurrent q)) := by
  intro V hV
  have hu : U ≤ V := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hV
  have hu' : n*s^2 ≤ V := hb.trans ((Nat.pow_le_pow_right hU (by decide : 3 ≤ 8)).trans hV)
  have ht := h V hu s hs ((Nat.le_mul_of_pos_left _ hn).trans hu')
  have hx : G.PacketApprox S M (((V:ℝ)^4)⁻¹) (bufferLength K P 11 V) 0
      (G.normalizedCurrent q) := by
    rw [← G.testCurrent_embed]
    exact PacketApprox.start hvS hv
  have he := hx.power ht.1 (C s).contraction (C s).spatial
    (show 0+n*s^2 ≤ V by omega)
  rw [zero_add] at he
  obtain ⟨w,_,hw,hw'⟩ := he
  have hi (x : G.form.H) : G.equilibrium.packet 0 1 x = x := by
    simp [Equilibrium.packet_apply,Equilibrium.wave,ph_zero,G.equilibrium.zero]
  refine ⟨w,hw,?_⟩
  have hw₁ := hw' 0 1
  rw [hi] at hw₁
  have hV' : 0 < (V:ℝ) := by exact_mod_cast hU.trans hu
  exact hw₁.trans ((mul_le_mul_of_nonneg_right
    (show ((n*s^2:ℕ):ℝ) ≤ (V:ℝ) by exact_mod_cast hu') (by positivity)).trans_eq
    (by field_simp))

def lagMajorant (G : GibbsLimit η β) (M : ℝ) (m : ℤ) :=
  1/(m:ℝ)^2 + G.localCoefficient^2 * exp (-(G.rate/4 * |(m:ℝ)|)) * M

theorem lagMajorant_summable (G : GibbsLimit η β) (M : ℝ) :
    Summable (G.lagMajorant M) :=
  (summable_one_div_int_pow.mpr (by decide : 1 < 2)).add
    (((summable_exp_neg_mul_abs (show 0 < G.rate/4 by have := G.decay; positivity)).mul_left
      (G.localCoefficient^2)).mul_right M)

theorem lagMajorant_nonneg (G : GibbsLimit η β) (hM : 0 ≤ M) (m : ℤ) :
    0 ≤ G.lagMajorant M m := by unfold lagMajorant; positivity

private theorem inverse_lag (hU : 1 ≤ U) (m : ℤ) (hm : 1 ≤ m.natAbs)
    (hu : U^8 ≤ V) (hv : m.natAbs ≤ V) :
    ((V:ℝ)^3)⁻¹ ≤ ((U:ℝ)^8)⁻¹ * (1/(m:ℝ)^2) := by
  have hu' : (U:ℝ)^8 ≤ V := by exact_mod_cast hu
  have hv' : |(m:ℝ)| ≤ V := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]; exact_mod_cast hv
  have h₁ : 1 ≤ |(m:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]; exact_mod_cast hm
  have h₂ : 0 < (U:ℝ) := by exact_mod_cast hU
  rw [one_div,← mul_inv,← sq_abs (m:ℝ),pow_succ' (V:ℝ)]
  exact inv_anti₀ (by positivity) (by gcongr)

theorem Localized.lag {y : G.form.H} (h : G.Localized K P U B M y)
    (hU : 1 ≤ U) (hg : G.margin ≤ U)
    (hl : ∀ V ≥ U, (3+bufferLength K P 11 V)^2 ≤ V)
    {v : Loc d} (hv : Supported v r) (hr : r ≤ 2*U^2) (hb : B ≤ U^3)
    (m : ℤ) (hm : G.cutoff K P U r B < m.natAbs) :
    ‖⟪G.form.embed v,G.form.T m y⟫_ℂ‖ ≤
      ‖G.form.embed v‖ * ((U:ℝ)^8)⁻¹ * G.lagMajorant M m := by
  let V := max (U^8) m.natAbs
  have hu : U^8 ≤ V := le_max_left _ _
  obtain ⟨w,hw,he⟩ := h V hu
  have hd := G.local_distant hv hw.support m (cutoff_far hU hg hl hr hb m hm.le)
  have h₁ := he.trans (inverse_lag hU m (by omega) hu (le_max_right _ _))
  have h₂ := cutoff_exp hU m hm.le
  have h₃ := hw.thermal G
  rw [show G.form.T m y = G.form.T m (y-G.form.embed w)+G.form.T m (G.form.embed w)
    by rw [map_sub,sub_add_cancel],inner_add_right]
  refine (norm_add_le ..).trans ((add_le_add (norm_inner_le_norm ..) hd).trans ?_)
  rw [LinearIsometry.norm_map]
  calc
    _ ≤ ‖G.form.embed v‖ * (((U:ℝ)^8)⁻¹ * (1/(m:ℝ)^2)) +
        G.localCoefficient^2 * (((U:ℝ)^8)⁻¹ * exp (-(G.rate/4 * |(m:ℝ)|))) *
          (‖G.form.embed v‖ * M) := by gcongr
    _ = _ := by unfold lagMajorant; ring

end GibbsLimit
end Kpz.ThermalTransport
