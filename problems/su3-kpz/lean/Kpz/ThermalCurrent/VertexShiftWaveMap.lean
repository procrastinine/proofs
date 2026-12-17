import Kpz.ThermalCurrent.VertexShiftStack
import Kpz.ThermalCurrent.VertexShiftWave
import Kpz.ThermalRegister.CutPreserve

/-!
# Waves commute with insertion of a new register
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


variable {A : CutSeries α d}

lemma LocalCut.mix {ι : Type} (s : Finset ι) {X : ι → CutSeries α d}
    (h : ∀ i, LocalCut (X i)) (c : ι → ℂ) :
    LocalCut (fun n => ∑ i ∈ s, c i • X i n) := by
  constructor
  · choose w hw using fun i => (h i).support
    refine ⟨s.sup w,?_⟩
    filter_upwards [(eventually_all_finset s).mpr fun i _ => hw i] with n hn b j hj
    refine (SU α j).comm_sum _ fun i hi => (SU α j).comm_smul _ ?_
    exact ((hn i hi).weaken (Finset.le_sup hi)) b j hj
  · choose C hC using fun i => (h i).bound
    refine ⟨∑ i ∈ s, ‖c i‖ * C i,?_⟩
    filter_upwards [(eventually_all_finset s).mpr fun i _ => hC i] with n hn
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hn i hi) (norm_nonneg _)

lemma LocalCut.wave (h : LocalCut A) (R : Gate α d) (k : ℝ) (N : ℕ) :
    LocalCut (waveCut R A k N) :=
  LocalCut.mix (Finset.range N) (h.shift true R) (fun j => ph k j)

lemma map_wave (R : Gate α d) (S : Gate γ d)
    (f : ∀ n, Joint α d (edges n+1) →⋆ₐ[ℂ] Joint γ d (edges n+1))
    (hf : ∀ {n r} {X : Joint α d (edges n+1)}, Middle n r X → r ≤ n →
      advanceCut S n (f n X) = f n (advanceCut R n X))
    (ha : LocalCut A) (k : ℝ) (N : ℕ) :
    ∀ᶠ n in atTop, waveCut S (fun t => f t (A t)) k N n = f n (waveCut R A k N n) := by
  have hx (j : ℕ) : ∀ᶠ n in atTop,
      shiftSide true S (fun t => f t (A t)) j n = f n (shiftSide true R A j n) := by
    induction j with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ j ih =>
      obtain ⟨r,hr⟩ := (ha.shift true R j).support
      filter_upwards [hr,ih,eventually_ge_atTop r] with n hn he hn'
      rw [shiftSide_succ,shiftSide_succ]
      change advanceCut S n (shiftSide true S _ j n) =
        f n (advanceCut R n (shiftSide true R A j n))
      rw [he,hf hn hn']
  filter_upwards [(eventually_all_finset (Finset.range N)).mpr fun j _ => hx j] with n hn
  unfold waveCut shiftCut
  rw [map_sum]
  exact sum_congr rfl fun j hj => by rw [hn j hj,map_smul]

end Auxiliary
namespace Train

variable {U : Train η R} {W : Train η S} {A : CutSeries α d} {Y : CutSeries γ d}
    {M k' : ℝ} {N : ℕ}

lemma NormBound.eventually_eq {D : CutSeries α d} (h : U.NormBound β A M)
    (he : ∀ᶠ n in atTop, D n = A n) : U.NormBound β D M := by
  intro ε hε
  filter_upwards [h ε hε,he] with n hn he'
  rwa [he']

variable [Nonempty α] [Nonempty γ]

lemma NormBound.wave_right (h : W.NormBound β (waveCut S Y k' N) M)
    (U : Train η R) (hy : LocalCut Y) :
    (U.combine W).NormBound β
      (waveCut (R.stack S) (fun n => includeRight R (n+2) (Y n)) k' N) M :=
  (h.right U (hy.wave S k' N)).eventually_eq
    (map_wave S (R.stack S) (fun n => includeRight R (n+2))
      (advanceCut_right R S) hy k' N)

lemma NormBound.wave_left (h : U.NormBound β (waveCut R A k' N) M)
    (W : Train η S) (ha : LocalCut A) :
    (U.combine W).NormBound β
      (waveCut (R.stack S) (fun n => includeLeft S (n+2) (A n)) k' N) M :=
  (h.left W (ha.wave R k' N)).eventually_eq
    (map_wave R (R.stack S) (fun n => includeLeft S (n+2))
      (advanceCut_left R S) ha k' N)

end Train
end Kpz.ThermalTransport
