module

public import Squeezing.VelocityPointerMove

@[expose] public section

/-!
# Transferring the finite-time predictor to the measured ensemble

The product of the original error with the charge gate is small for
each fixed clipping radius. For the other terms, uniform multiplier
bounds and the two charge-tail estimates suffice in successive limits.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

section Limits

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {ρ U V : ∀ i, Op (N i)} {C : ℝ}

theorem add_limit (h : ∀ᶠ i in l, 0 ≤ ρ i)
    (hu : Tendsto (fun i => Ward.prepared (ρ i) (U i)) l (𝓝 0))
    (hv : Tendsto (fun i => Ward.prepared (ρ i) (V i)) l (𝓝 0)) :
    Tendsto (fun i => Ward.prepared (ρ i) (U i+V i)) l (𝓝 0) := by
  have ht := hu.add hv
  rw [add_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => Ward.prepared_nonneg)
    (h.mono fun _ hp => Ward.prepared_add hp) ht

theorem sub_limit (h : ∀ᶠ i in l, 0 ≤ ρ i)
    (hu : Tendsto (fun i => Ward.prepared (ρ i) (U i)) l (𝓝 0))
    (hv : Tendsto (fun i => Ward.prepared (ρ i) (V i)) l (𝓝 0)) :
    Tendsto (fun i => Ward.prepared (ρ i) (U i-V i)) l (𝓝 0) := by
  have ht := hu.add hv
  rw [add_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => Ward.prepared_nonneg)
    (h.mono fun _ hp => Ward.prepared_sub hp) ht

theorem multiple_limit (h : ∀ᶠ i in l, 0 ≤ ρ i) (z : ℂ)
    (hu : Tendsto (fun i => Ward.prepared (ρ i) (U i)) l (𝓝 0)) :
    Tendsto (fun i => Ward.prepared (ρ i) (z • U i)) l (𝓝 0) := by
  have hh := hu.const_mul ‖z‖
  rw [mul_zero] at hh
  exact hh.congr' (h.mono fun _ hp => (Ward.prepared_smul hp).symm)

theorem factor_limit (h : ∀ᶠ i in l, 0 ≤ ρ i) (hu : ∀ᶠ i in l, ‖U i‖ ≤ C)
    (hv : Tendsto (fun i => Ward.prepared (ρ i) (V i)) l (𝓝 0)) :
    Tendsto (fun i => Ward.prepared (ρ i) (U i*V i)) l (𝓝 0) := by
  have ht := hv.const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => Ward.prepared_nonneg) ?_ ht
  filter_upwards [h,hu] with i hi ui
  exact (Ward.prepared_mul hi).trans (mul_le_mul_of_nonneg_right ui Ward.prepared_nonneg)

end Limits

variable {d : Scale} {β r : ℝ} {s : Sample d β r}
  {F A σ : ∀ n, Op (s.size n)} {C D M : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {T : ∀ n, ι n → Op (s.size n)}

def Inputs (s : Sample d β r) (σ : ∀ n, Op (s.size n)) (T : ∀ n, ι n → Op (s.size n)) :=
  ∀ᶠ n in atTop, Compatible (s.m n).H (s.m n).Q (σ n) (T n) β

theorem gate_rest_limit (b : ∀ n, (s.m n).Frame)
    (c : Inputs s σ T)
    (hw : ∀ᶠ n in atTop, workload (s.m n).H (T n) β ≤ M)
    (hf : ∀ n, Charged (s.m n).Q (F n) 1)
    (hm : ∀ᶠ n in atTop, Multiplier (s.m n).H (F n) β C)
    (htail : Tendsto (fun z => thermal (s.m z.2).H (remnant (b z.2) (d.step z.2) z.1) β)
      successive (𝓝 0)) :
    Tendsto (fun z => Ward.prepared (σ z.2)
      (F z.2*(1-gate (b z.2) (d.step z.2) z.1))) successive (𝓝 0) := by
  have hz : Tendsto (fun z => thermal (s.m z.2).H
      (1-gate (b z.2) (d.step z.2) z.1) β) successive (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => thermal_nonneg) ?_ htail
    filter_upwards [cut.eventually (eventually_ge_atTop (1:ℝ))] with z hz
    exact gate_small (b z.2) _ _ hz
  have hh : ∀ᶠ z in successive, work (s.m z.2).H (1-gate (b z.2) (d.step z.2) z.1) β ≤ 2 := by
    filter_upwards [cut.eventually (eventually_ge_atTop (0:ℝ))] with z hz
    exact (work_commute (s.m z.2).hH (gate_rest _ _ _) _).trans (gate_rest_norm _ _ hz)
  have h₁ : ∀ᶠ z in successive, Multiplier (s.m z.2).H
      (F z.2*(1-gate (b z.2) (d.step z.2) z.1)) β (C*2) := by
    filter_upwards [size.eventually hm,cut.eventually (eventually_ge_atTop (0:ℝ))] with z h h'
    apply Multiplier.times h (s.m z.2).hH
    rw [regular_commute (gate_rest _ _ _)]
    exact gate_rest_norm _ _ h'
  exact direct_limit (N:=fun z : ℝ × ℕ => s.size z.2)
    (T:=fun z => T z.2) (σ:=fun z => σ z.2)
    (fun z => (s.m z.2).hH) (fun z => (s.m z.2).hQ) s.temp.le (size.eventually c)
    (size.eventually hw) (fun z => (hf z.2).mul (gate_rest_charge (b z.2) _ _)) h₁
    (left_limit (D:=fun z : ℝ × ℕ => F z.2) (size.eventually hm) hh hz)

theorem gate_main_limit (b : ∀ n, (s.m n).Frame)
    (c : Inputs s σ T)
    (hw : ∀ᶠ n in atTop, workload (s.m n).H (T n) β ≤ M)
    (hf : ∀ n, Charged (s.m n).Q (F n) 1)
    (hm : ∀ᶠ n in atTop, Multiplier (s.m n).H (F n) β C)
    (ha : ∀ n, Charged (s.m n).Q (A n) 1)
    (hc : ∀ᶠ n in atTop, ‖A n‖ ≤ D)
    (hz : Tendsto (fun n => thermal (s.m n).H
      (F n-A n*axial (s.m n).Q (d.step n)) β) atTop (𝓝 0)) :
    Tendsto (fun z => Ward.prepared (σ z.2)
      ((F z.2-A z.2*axial (s.m z.2).Q (d.step z.2))*gate (b z.2) (d.step z.2) z.1))
      successive (𝓝 0) := by
  apply fixed (F:=fun k n => Ward.prepared (σ n)
    ((F n-A n*axial (s.m n).Q (d.step n))*gate (b n) (d.step n) k))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with k hk
  refine direct_limit (fun n => (s.m n).hH) (fun n => (s.m n).hQ) s.temp.le c hw
    (r:=1+0) ?_ (C:=C*1+D*k) ?_ ?_
  · intro n
    apply Charged.mul _ (Charged.zero.mpr (gate_fixed _ _ _))
    have hq := (ha n).mul ((Charged.zero.mpr (Commute.refl (s.m n).Q)).smul (d.step n:ℂ))
    rw [add_zero] at hq
    exact (hf n).sub hq
  · filter_upwards [hm,hc] with n hfn han
    exact gated_multiplier (b n) (d.step n) hk hfn han
  exact squeeze_zero (fun _ => thermal_nonneg) (fun n => gate_contract (b n) _ _ hk _) hz

theorem transferred (b : ∀ n, (s.m n).Frame)
    (c : Inputs s σ T) (ht : ∀ᶠ n in atTop, basisTrace (σ n) = 1)
    (hw : ∀ᶠ n in atTop, workload (s.m n).H (T n) β ≤ M)
    (hf : ∀ n, Charged (s.m n).Q (F n) 1)
    (hm : ∀ᶠ n in atTop, Multiplier (s.m n).H (F n) β C)
    (ha : ∀ n, Charged (s.m n).Q (A n) 1)
    (hc : ∀ᶠ n in atTop, ‖A n‖ ≤ D)
    (hal : Tendsto (fun n => Ward.prepared (σ n) (A n-1)) atTop (𝓝 0))
    (hz : Tendsto (fun n => thermal (s.m n).H
      (F n-A n*axial (s.m n).Q (d.step n)) β) atTop (𝓝 0))
    (htail : Tendsto (fun z => thermal (s.m z.2).H (remnant (b z.2) (d.step z.2) z.1) β)
      successive (𝓝 0))
    (hout : Tendsto (fun z => Ward.prepared (σ z.2) (remnant (b z.2) (d.step z.2) z.1))
      successive (𝓝 0)) :
    Tendsto (fun n => Ward.prepared (σ n) (F n-axial (s.m n).Q (d.step n))) atTop (𝓝 0) := by
  have hs : ∀ᶠ n in atTop, 0 ≤ σ n := c.mono fun _ h => h.positive
  have hσ : ∀ᶠ z in successive, 0 ≤ σ z.2 := size.eventually hs
  have h₁ := gate_main_limit b c hw hf hm ha hc hz
  have h₂ := gate_rest_limit b c hw hf hm htail
  have h₃ := move_limit b ha hs ht hc hal
  apply project
  refine (sub_limit hσ (add_limit hσ (add_limit hσ h₁ h₂) h₃) hout).congr' ?_
  filter_upwards [cut.eventually (eventually_ge_atTop (0:ℝ))] with z hk
  simp only [remnant,sub_mul,mul_sub,mul_one,mul_assoc,gate_clips (b z.2) (d.step z.2) hk]
  congr 1
  abel

end Squeezing.Velocity.Pointer
