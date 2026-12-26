import Kpz.ThermalCorrected.SpinPair

/-!
# Absolute sum of the responses

The response is bounded by a sum over strings of groups of cells with
absolute values. Its sum over all distances is controlled by the gap of
the absolute transfer weights.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow

namespace Renewal

variable {J : Type} {q : J → ℂ} {len : J → ℕ} {items : ℕ → Finset J} {g : ℕ → ℝ} {e : ℕ}

/-- Sum over strings of absolute transfer weights before a source. -/
def majorant (g : ℕ → ℝ) (q : J → ℂ) (len : J → ℕ) (items : ℕ → Finset J) (e D : ℕ) : ℝ :=
  if e ≤ D then ∑ l ∈ Lengths.strings len items (D-e), ‖weight q l‖ * g (D-e-duration len l) else 0

lemma majorant_nonneg (hg : ∀ k, 0 ≤ g k) (D : ℕ) : 0 ≤ majorant g q len items e D := by
  rw [majorant]
  split
  · exact sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) (hg _)
  · exact le_rfl

/-- The sum over all distances factorizes. -/
theorem majorant_sum (h : Lengths len items) (hg : ∀ k, 0 ≤ g k) {A B : ℝ}
    (hA : HasSum (fun l => ‖weight q l‖) A) (hB : HasSum g B) (t : Finset ℕ) :
    ∑ D ∈ t, majorant g q len items e D ≤ A*B := by
  classical
  have hs := hA.mul hB (hA.summable.mul_of_nonneg hB.summable (fun _ => norm_nonneg _) hg)
  let u : Finset ((_ : ℕ) × List J) :=
    (t.filter (e ≤ ·)).sigma fun D => Lengths.strings len items (D-e)
  have h₁ : ∑ D ∈ t, majorant g q len items e D =
      ∑ z ∈ u, ‖weight q z.2‖ * g (z.1-e-duration len z.2) := by
    simp only [majorant]
    rw [← sum_filter,sum_sigma]
  have h₂ : Set.InjOn (fun z : (_ : ℕ) × List J => (z.2,z.1-e-duration len z.2)) u := by
    rintro ⟨D,l⟩ hz ⟨D',l'⟩ hz' hh
    obtain ⟨h₃,h₄⟩ := mem_sigma.mp (mem_coe.mp hz)
    obtain ⟨h₃',h₄'⟩ := mem_sigma.mp (mem_coe.mp hz')
    have h₅ := (mem_filter.mp h₃).2
    have h₅' := (mem_filter.mp h₃').2
    rw [h.mem_strings] at h₄ h₄'
    simp only [Prod.mk.injEq] at hh h₄ h₄' h₅ h₅'
    obtain ⟨rfl,h₆⟩ := hh
    have : D = D' := by omega
    subst this
    rfl
  rw [h₁,← sum_image (g:=fun z : (_ : ℕ) × List J => (z.2,z.1-e-duration len z.2))
    (f:=fun z : List J × ℕ => ‖weight q z.1‖ * g z.2) h₂]
  exact sum_le_hasSum _ (fun z _ => mul_nonneg (norm_nonneg _) (hg _)) hs

end Renewal

namespace SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d e s m δ D : ℕ} [NeZero d] {J γ : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}

/-- Uniform bound for the source at distance e+k. -/
def driveAt (R : Cluster.Rates (law η β Θ) m) (e : ℕ) (f σ : ℝ) (k : ℕ) : ℝ :=
  R.drivePrice f σ * ((1+(e:ℝ)+k)*(R.cutRate^2)^k)

lemma driveAt_sum (R : Cluster.Rates (law η β Θ) m) {f σ : ℝ} (hf : 0 ≤ f) (hσ : 0 ≤ σ) :
    (∀ k, 0 ≤ driveAt R e f σ k) ∧ Summable (driveAt R e f σ) ∧
      ∑' k, driveAt R e f σ k ≤ R.driveMass e f σ := by
  have h₀ := drivePrice_nonneg R hf hσ
  have hx := (decay_pos R).le
  have h₁ (k : ℕ) : 0 ≤ driveAt R e f σ k := by unfold driveAt; positivity
  have h₂ := (drive_summable R e).mul_left (R.drivePrice f σ)
  have h₃ (k : ℕ) : driveAt R e f σ k ≤ R.drivePrice f σ*((1+(e:ℝ)+k)^2*(R.cutRate^2)^k) := by
    unfold driveAt
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)) h₀
    have : (0:ℝ) ≤ (e:ℝ)+k := by positivity
    nlinarith
  have h₄ := h₂.of_nonneg_of_le h₁ h₃
  exact ⟨h₁,h₄,(h₄.tsum_le_tsum h₃ h₂).trans_eq tsum_mul_left⟩

namespace Sweeps
variable (H : Sweeps W S e (J/s)) (hs : 0 < s) (hJ : 0 ≤ J) (hc : ∀ i, η.Conserves (S i))
  (R : Cluster.Rates (law η β Θ) m) (hq : 2*(J/s) ≤ R.q) (hm : e ≤ m+1)
include H hs hJ hc hq hm

/-- The transfer of groups of cells between the cuts. -/
def _root_.Kpz.ThermalTransport.FiniteRow.SpinMoment.flow (Θ : Scale (Block.Z η β))
    (W : ∀ n, Steps (Joint (SymIdx 2 s) d n)) (e m : ℕ) : Cluster m → ℂ :=
  Cluster.transfer (law η β Θ) (ratio η β W e)

lemma reply_major (he : e ≤ δ) (hD : e ≤ D) :
    ‖reply Θ W S e δ D‖ ≤ majorant (driveAt R e (probeCost J ‖S 2‖ e) ‖S 2‖) (flow Θ W e m)
      Cluster.size (Cluster.upTo m) e D := by
  rw [H.reply_series hc hs hm he hD,majorant,ite_eq_left hD]
  refine norm_sum_le_of_le _ fun l hl => ?_
  have hl' := (Cluster.lengths m).mem_strings.mp hl
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := H.drive_bound (Θ:=Θ) hs R hq hm he
    (fun D hD => measured_small (H.strip _) hs hJ hD (by omega))
    (fun D hD => measured_axis' (H.strip _) hs hJ hD (by omega)) (D-e-duration Cluster.size l)
  rwa [show e+(D-e-duration Cluster.size l) = D-duration Cluster.size l by omega] at h

omit H hs hJ hc hq hm in
/-- The sum of the bounds for the response. -/
theorem major_sum (hJ : 0 ≤ J) (hγ : 0 < γ)
    (hf : Summable fun c => ‖flow Θ W e m c‖) (hf' : ∑' c, ‖flow Θ W e m c‖ ≤ 1-γ)
    (t : Finset ℕ) :
    ∑ D ∈ t, majorant (driveAt R e (probeCost J ‖S 2‖ e) ‖S 2‖) (flow Θ W e m)
      Cluster.size (Cluster.upTo m) e D ≤ γ⁻¹*R.driveMass e (probeCost J ‖S 2‖ e) ‖S 2‖ := by
  have hp := probeCost_nonneg (e:=e) hJ (norm_nonneg (S 2))
  obtain ⟨h₁,h₂,h₃⟩ := driveAt_sum (e:=e) R hp (norm_nonneg (S 2))
  have h₄ := absolute_series hf.hasSum (hf'.trans_lt (sub_lt_self 1 hγ))
  refine (majorant_sum (Cluster.lengths m) h₁ h₄ h₂.hasSum t).trans ?_
  refine mul_le_mul ?_ h₃ (tsum_nonneg h₁) (inv_nonneg.mpr hγ.le)
  exact inv_anti₀ hγ (by linarith)

end Sweeps

end SpinMoment

end Kpz.ThermalTransport.FiniteRow
