import Kpz.ThermalTransport.Intrinsic

/-!
# The packet norm of an observable on a finite interval

The number of translations at which two local observables can have
a substantial correlation grows at most linearly in their support
radii. At the remaining translations the thermal correlation decays
exponentially, uniformly in the two observables after normalization.
This yields the square-root dependence of the packet norm on support.
-/

noncomputable section
open Kpz.Setting Real
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

namespace Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H)

theorem packet_sq_le (x : H) (k : ℝ) (W : ℕ)
    (hs : Summable (fun m => ‖⟪x,E.T m x⟫_ℂ‖)) :
    ‖E.packet k W x‖^2 ≤ ∑' m, ‖⟪x,E.T m x⟫_ℂ‖ := by
  let f (m : ℤ) := (cN W m : ℂ) * (ph k m * ⟪x,E.T m x⟫_ℂ) / W
  have hb (m : ℤ) : ‖f m‖ ≤ ‖⟪x,E.T m x⟫_ℂ‖ := by
    unfold f
    rw [norm_div,norm_mul,norm_mul,norm_ph,one_mul,Complex.norm_natCast,
      Complex.norm_natCast,mul_comm]
    rcases Nat.eq_zero_or_pos W with hW|hW
    · rw [hW,Nat.cast_zero,div_zero]; exact norm_nonneg _
    · rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast cN_le W m) (norm_nonneg _)
  have h := hs.of_norm_bounded hb
  have he : ⟪E.packet k W x,E.packet k W x⟫_ℂ = ∑' m, f m := by
    rw [packet_pair]
    have hw := E.wave_pairing x x k 0 W
    simp only [E.time_zero] at hw
    rw [hw,div_eq_mul_inv,← tsum_mul_right]
    exact tsum_congr fun _ => (div_eq_mul_inv _ _).symm
  have hi : ‖⟪E.packet k W x,E.packet k W x⟫_ℂ‖ = ‖E.packet k W x‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  rw [← hi,he]
  exact (norm_tsum_le_tsum_norm h.norm).trans (h.norm.tsum_le_tsum hb hs)

end Equilibrium

namespace GibbsLimit

variable {d r s : ℕ} [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)

def margin := ⌈log G.localBase / (G.rate/2)⌉₊

def tailMass := G.localCoefficient^2 * ∑' m : ℤ, exp (-(G.rate/2 * |(m:ℝ)|))

theorem tailMass_nonneg : 0 ≤ G.tailMass :=
  mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => (exp_pos _).le)

theorem local_distant {v w : Loc d} (hv : Supported v r) (hw : Supported w s) (m : ℤ)
    (hm : G.margin * (r+s) ≤ m.natAbs) :
    ‖⟪G.form.embed v,G.form.T m (G.form.embed w)⟫_ℂ‖ ≤
      G.localCoefficient^2 * exp (-(G.rate/2 * |(m:ℝ)|)) *
        (‖G.form.embed v‖ * ‖G.form.embed w‖) := by
  have hr := half_pos G.decay
  have h₁ : log G.localBase ≤ (G.margin:ℝ) * (G.rate/2) :=
    (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have h₂ : (G.margin:ℝ) * ((r+s:ℕ):ℝ) ≤ |(m:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hm
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (r+s))
  have h₄ := mul_le_mul_of_nonneg_right h₂ hr.le
  have hb : G.localBase^(r+s) * exp (-(G.rate * |(m:ℝ)|)) ≤ exp (-(G.rate/2 * |(m:ℝ)|)) := by
    conv_lhs => lhs; lhs; rw [← exp_log (zero_lt_one.trans_le G.localBase_ge)]
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    linarith
  refine (G.local_cluster hv hw m).trans ?_
  calc
    _ = G.localCoefficient^2 * (G.localBase^(r+s) * exp (-(G.rate * |(m:ℝ)|))) *
        (‖G.form.embed v‖ * ‖G.form.embed w‖) := by ring
    _ ≤ _ := by gcongr

/-- An absolute correlation sum, with a prefactor linear in support. -/
theorem local_sum {v w : Loc d} (hv : Supported v r) (hw : Supported w s) :
    Summable (fun m => ‖⟪G.form.embed v,G.form.T m (G.form.embed w)⟫_ℂ‖) ∧
      ∑' m, ‖⟪G.form.embed v,G.form.T m (G.form.embed w)⟫_ℂ‖ ≤
        (2 * (G.margin:ℝ) * ((r+s:ℕ):ℝ) + 1 + G.tailMass) *
          (‖G.form.embed v‖ * ‖G.form.embed w‖) := by
  let n := G.margin * (r+s)
  let S := Finset.Icc (-(n:ℤ)) n
  let f (m : ℤ) := if m ∈ S then (1:ℝ) else 0
  let g (m : ℤ) := G.localCoefficient^2 * exp (-(G.rate/2 * |(m:ℝ)|))
  have hf : Summable f := summable_of_ne_finset_zero (s := S) fun m hm => ite_eq_right hm
  have hg : Summable g := (summable_exp_neg_mul_abs (half_pos G.decay)).mul_left _
  let z := ‖G.form.embed v‖ * ‖G.form.embed w‖
  have hz : 0 ≤ z := by unfold z; positivity
  have hb (m : ℤ) : ‖⟪G.form.embed v,G.form.T m (G.form.embed w)⟫_ℂ‖ ≤ (f m + g m) * z := by
    by_cases hm : m ∈ S
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [LinearIsometry.norm_map]
      exact le_mul_of_one_le_left hz (by
        unfold f g
        rw [ite_eq_left hm]
        exact le_add_of_nonneg_right (by positivity))
    · have hn : n ≤ m.natAbs := by simp only [S,Finset.mem_Icc] at hm; omega
      rw [show f m = 0 from ite_eq_right hm,zero_add]
      exact G.local_distant hv hw m hn
  have ht := (hf.add hg).mul_right z
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb ht
  refine ⟨hs,(hs.tsum_le_tsum hb ht).trans_eq ?_⟩
  have hf' : ∑' m, f m = 2 * (G.margin:ℝ) * ((r+s:ℕ):ℝ) + 1 := by
    rw [tsum_eq_sum (s := S) (fun m hm => show f m = 0 from ite_eq_right hm),
      Finset.sum_congr rfl (fun m hm => show f m = 1 from ite_eq_left hm),Finset.sum_const,
      nsmul_eq_mul,mul_one]
    have hc : S.card = 2*n+1 := by rw [Int.card_Icc]; omega
    rw [hc]
    unfold n
    push_cast
    ring
  rw [tsum_mul_right,hf.tsum_add hg,hf']
  unfold g tailMass
  rw [tsum_mul_left]

def packetFactor (r : ℕ) := Real.sqrt (4 * G.margin * (r:ℝ) + 1 + G.tailMass)

theorem packet_of_supported {v : Loc d} (hv : Supported v r) (k : ℝ) (W : ℕ) :
    ‖G.equilibrium.packet k W (G.form.embed v)‖ ≤ G.packetFactor r * ‖G.form.embed v‖ := by
  have hs := G.local_sum hv hv
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
  have h₀ := G.tailMass_nonneg
  rw [mul_pow,sq_sqrt (by positivity)]
  exact (G.equilibrium.packet_sq_le (G.form.embed v) k W hs.1).trans
    (hs.2.trans_eq (by push_cast; ring))

end GibbsLimit
end Kpz.ThermalTransport
