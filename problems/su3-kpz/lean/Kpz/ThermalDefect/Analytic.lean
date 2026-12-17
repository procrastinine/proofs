import Kpz.ThermalDefect.Pencil
import Kpz.ThermalCorrected.EdgeResponse

/-!
# A holomorphic germ through every finite real inverse temperature

For two arbitrary Hermitian bonds, a linear interpolation of the bulk
couplings can be combined with holomorphic variation of a local defect.
There is no commutation hypothesis on the bonds or the two boundary terms.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

open Kpz.Yangian.Thermodynamic Metric
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] (η θ : Bond d) (A B : ℂ → Term α d)


def ratioLimit (x : ℝ) (w : ℂ) :=
  limit (affineBond η θ x) 1 (A w + (x:ℂ) • B w)

theorem germ_zero {c : ℂ} (ha : AnalyticAt ℂ A c) (hb : AnalyticAt ℂ B c) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (0,c) ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 (0,c), g ((p.1:ℂ),p.2) = ratioLimit η θ A B p.1 p.2 := by
  let K := ‖η.h‖ + ‖θ.h‖ + ‖A c‖ + ‖B c‖ + 1
  have hk : 0 ≤ K := by unfold K; positivity
  have h := (ha.continuousAt.norm.add hb.continuousAt.norm).eventually
    (gt_mem_nhds (show ‖A c‖ + ‖B c‖ < K by
      unfold K; linarith [norm_nonneg η.h,norm_nonneg θ.h]))
  obtain ⟨s,hs,h₀⟩ := Metric.eventually_nhds_iff_ball.mp
    (h.and (ha.eventually_analyticAt.and hb.eventually_analyticAt))
  have h₁ : ∀ w ∈ ball c s, ‖A w‖ + ‖B w‖ ≤ K := fun _ hw => (h₀ _ hw).1.le
  have had : DifferentiableOn ℂ A (ball c s) := fun _ hw =>
    (h₀ _ hw).2.1.differentiableAt.differentiableWithinAt
  have hbd : DifferentiableOn ℂ B (ball c s) := fun _ hw =>
    (h₀ _ hw).2.2.differentiableAt.differentiableWithinAt
  obtain ⟨C,q,hc,hq,hr,hg⟩ := uniform_steps K 1 hk
  have hd : ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 1 → ∀ w ∈ ball c s,
      ‖quotients (numerator η θ A B) (openPartition η θ) (n+1) (x,w) -
        quotients (numerator η θ A B) (openPartition η θ) n (x,w)‖ ≤ C*q^n := by
    filter_upwards [eventually_ge_atTop 2] with n hn x hx w hw
    rw [quotients_real,quotients_real]
    apply hg n hn
    · refine (affineBond_cost η θ hx).trans ?_
      unfold K
      linarith [norm_nonneg (A c),norm_nonneg (B c)]
    · refine (norm_add_le _ _).trans ((add_le_add le_rfl ?_).trans (h₁ _ hw))
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
  obtain ⟨g,hg,ht⟩ := (controlled η θ A B hk h₁).analytic
    (openPartition_normalized η θ) (openPartition_regular η θ) hs
    (numerator_differentiable η θ A B had hbd) hq hr hc hd
  refine ⟨g,hg,?_⟩
  have hmap : Tendsto (fun p : ℝ × ℂ => ((p.1:ℂ),p.2)) (𝓝 (0,c)) (𝓝 (0,c)) := by
    simpa using (show Continuous (fun p : ℝ × ℂ => ((p.1:ℂ),p.2)) by fun_prop).tendsto (0,c)
  filter_upwards [hmap.eventually ht] with p hp
  simp only [quotients_real] at hp
  exact tendsto_nhds_unique hp (single_limit _ _ _)

theorem germ (t : ℝ) {c : ℂ} (ha : AnalyticAt ℂ A c) (hb : AnalyticAt ℂ B c) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g ((t:ℂ),c) ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 (t,c), g ((p.1:ℂ),p.2) = ratioLimit η θ A B p.1 p.2 := by
  let A' := fun z => A z + (t:ℂ) • B z
  have hA : AnalyticAt ℂ A' c := ha.add ((analyticAt_const (v:=(t:ℂ))).smul hb)
  obtain ⟨g,hg,hs⟩ := germ_zero (affineBond η θ t) θ A' B hA hb
  let L := fun p : ℂ × ℂ => (p.1-(t:ℂ),p.2)
  have hL : AnalyticAt ℂ L ((t:ℂ),c) :=
    (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  refine ⟨g ∘ L,AnalyticAt.comp ?_ hL,?_⟩
  · simpa only [L,sub_self] using hg
  have ht : Tendsto (fun p : ℝ × ℂ => (p.1-t,p.2)) (𝓝 (t,c)) (𝓝 (0,c)) := by
    simpa using (show Continuous (fun p : ℝ × ℂ => (p.1-t,p.2)) by fun_prop).tendsto (t,c)
  filter_upwards [ht.eventually hs] with p hp
  change g ((p.1:ℂ) - t,p.2) = _
  rw [← Complex.ofReal_sub,hp,ratioLimit,ratioLimit,affineBond_shift,add_sub_cancel,
    show A' p.2 + ((p.1-t:ℝ):ℂ) • B p.2 = A p.2 + (p.1:ℂ) • B p.2 by
      rw [Complex.ofReal_sub,sub_smul]; unfold A'; abel]

end Kpz.ThermalDefect
