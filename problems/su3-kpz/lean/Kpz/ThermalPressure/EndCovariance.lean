import Kpz.ThermalPressure.EndSpinWard
import Kpz.YangianBoundary.CanonicalDecay

/-!
# The end susceptibility and the bulk crossing moment
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}

open Kpz.Yangian.RationalSquare
variable (hc : width c + 1 ≤ m)

lemma canonical_apart (η : Bond d)
    {A B : ∀ n, Obs d (edges n+1)} {F D : ℝ}
    (he : ∀ n, (Before (n+2) (A n) ∧ After (edges n) (B n)) ∨
      (After (n+2) (A n) ∧ Before 1 (B n)))
    (ha : ∀ n, ‖A n‖ ≤ F * ((edges n+1:ℕ):ℝ))
    (hb : ∀ n, ‖B n‖ ≤ D) :
    Tendsto (fun n => canonical (chainH η n) (A n) (B n)) atTop (𝓝 0) := by
  obtain ⟨C,ρ,hc,hp,hr,h⟩ := FiniteRange.canonical_decay (by decide : 1 ≤ 2)
    (norm_nonneg η.h) 1
  have hf : 0 ≤ F := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (ha 0)) (by positivity)
  have hd : 0 ≤ D := (norm_nonneg _).trans (hb 0)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hp.le hr).const_mul (C*5*F*D)
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hu : ∑ i, chainTerms η n i = chainH η n := by
    simpa only [one_smul] using chain_total η n 1
  rw [← hu,pow_one]
  have hs : ∃ a b : ℕ, n ≤ b-a ∧
      ((Before a (A n) ∧ After b (B n) ∧ edges n+1 ≤ b+1) ∨
       (After b (A n) ∧ Before a (B n) ∧ a ≤ 1)) := by
    rcases he n with he|he
    · exact ⟨n+2,edges n,by unfold edges; omega,Or.inl ⟨he.1,he.2,le_rfl⟩⟩
    · exact ⟨1,n+2,by omega,Or.inr ⟨he.1,he.2,le_rfl⟩⟩
  obtain ⟨a,b,hab,he⟩ := hs
  refine (h (chain_range η n) (a:=a) (b:=b) (by omega) he).trans ?_
  have hρ := pow_le_pow_of_le_one hp.le hr.le hab
  have he' : ((edges n+1:ℕ):ℝ) ≤ 5*n := by
    exact_mod_cast (by unfold edges; omega : edges n+1 ≤ 5*n)
  calc
    _ ≤ C * ρ^n * (F * (5*n)) * D := by
      have ha' := (ha n).trans (mul_le_mul_of_nonneg_left he' hf)
      have hb' := hb n
      gcongr
    _ = _ := by ring

theorem end_charge_limit :
    Tendsto (fun n => gibbs (chainH (Q.cellEnergy hc) n) 1
      (Q.leftTerm v c m n * charge (cellSpin (V.act v) m))) atTop
      (𝓝 (-(G.Cadj:ℂ)/2 * (Q.moment v c:ℂ))) := by
  let S := cellSpin (V.act v) m
  let η := Q.cellEnergy hc
  let A := fun n => Q.leftTerm v c m n
  let B := fun n => Q.rightTerm v c m n
  have hh (n : ℕ) : chainQ S n = segmentSpin (L:=edges n+1) S 0 (n+2) :=
    left_segment _ _
  have h₁ := canonical_apart η (A:=chainQ S) (B:=B) (F:=‖S‖)
    (fun n => Or.inl ⟨by rw [hh]; exact segmentSpin_before _ _ _,(Q.rightTerm_bounds v c m n).1⟩)
    (fun n => by rw [hh]; exact segmentSpin_norm ..) (fun n => (Q.rightTerm_bounds v c m n).2)
  have h₂ := canonical_apart η (A:=fun n => segmentSpin S (n+2) (edges n+1)) (B:=A)
    (F:=‖S‖) (fun n => Or.inr ⟨segmentSpin_after _ _ _,(Q.leftTerm_bounds hc v n).1⟩)
    (fun _ => segmentSpin_norm ..) (fun n => (Q.leftTerm_bounds hc v n).2)
  have hm := (Complex.continuous_ofReal.tendsto _).comp (Q.cellMoment_limit hc v 1)
  rw [one_smul] at hm
  have hr := (((hm.const_mul (-(G.Cadj:ℂ)/2)).add h₁).add h₂)
  rw [add_zero,add_zero] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [total_pair Q v hc hn,Function.comp_apply,fullMoment_real _ _ (cellSpin_star (V.act_herm v))]

theorem end_covariance_limit :
    Tendsto (fun n => canonical (chainH (Q.cellEnergy hc) n) (Q.leftTerm v c m n)
      (Q.leftTerm v c m n)) atTop
      (𝓝 ((G.Cadj:ℂ)/2 * ((c 0:ℂ)*ntr (V.act v * V.act v) +
        (G.Cadj:ℂ)/2 * (Q.moment v c:ℂ)))) := by
  have ha := canonical_apart (Q.cellEnergy hc) (A:=fun n => Q.leftTerm v c m n)
    (B:=fun n => Q.rightTerm v c m n) (F:=farCost Q c (V.act v))
    (fun n => Or.inl ⟨(Q.leftTerm_bounds hc v n).1.weaken (by omega),
      (Q.rightTerm_bounds v c m n).1⟩)
    (fun n => by
      have hh := (Q.leftTerm_bounds hc v n).2
      exact hh.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hh) (by exact_mod_cast
        (by omega : 1 ≤ edges n+1))))
    (fun n => (Q.rightTerm_bounds v c m n).2)
  have hh := (((end_charge_limit Q v hc).const_sub ((c 0:ℂ)*ntr (V.act v * V.act v))).const_mul
    ((G.Cadj:ℂ)/2)).add ha
  rw [add_zero,neg_div,neg_mul,sub_neg_eq_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (left_covariance Q v hc hn).symm

end Kpz.ThermalPressure
