import Kpz.ThermalVertex.Coefficients

/-!
# The first difference after taking the register trace

For an operator supported away from the tested site, cyclicity of
the register trace leaves a commutator between two coefficients of
the vertex. This is controlled by the commutator on two sites and
therefore gains a power of the auxiliary spin.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n}

theorem trace_term (X Z : Mat α) (U Y : One d) (hm : VertexOff V i M) :
    ptrA (auxHom α _ X * siteHom α _ (loc i U) *
      adM (auxHom α _ Z * siteHom α _ (loc i Y)) M) =
      loc i U * (loc i Y * vertexMoment M (adM X Z)) := by
  rw [aux_site_comm,Matrix.mul_assoc,ptrA_siteHom_mul,← vertexMoment_apply,
    vertexMoment_inner (free_site hm _)]

theorem trace_expansion (R : Gate α d) (hm : VertexOff V i M) :
    ptrA (vertexDelta R i M) = -(∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      loc i (eu p.1 p.2) * (loc i (eu q.1 q.2) *
        vertexMoment M (adM (entry p.1 p.2 R.Rᴴ) (entry q.1 q.2 R.R)))) := by
  have hd : vertexDelta R i M = -((R.Rg i)ᴴ * adM (R.Rg i) M) := by
    rw [vertexDelta_apply,ad_apply,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
      (R.Rg_unitary _).1,Matrix.one_mul,neg_sub]
  rw [hd,Gate.Rg,← thA_conjTranspose,place_entries,place_entries,← ptrAL_apply,map_neg]
  have had {ι : Type} [Fintype ι] (f : ι → Joint α d n) :
      adM (∑ a, f a) M = ∑ a, adM (f a) M := by
    simp only [ad_apply,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [had,Finset.sum_mul,map_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum,map_sum]
  refine sum_congr rfl fun q _ => ?_
  exact trace_term _ _ _ _ hm

variable [NeZero d] [Nonempty α]

theorem trace_term_bound (R : Gate α d) (i : Fin n) (M : Joint α d n)
    (p q : Fin d × Fin d) :
    ‖loc i (eu p.1 p.2) * (loc i (eu q.1 q.2) *
      vertexMoment M (adM (entry p.1 p.2 R.Rᴴ) (entry q.1 q.2 R.R)))‖ ≤
      ‖adM (R.Rg (0 : Fin 2)) (R.Rg 1)‖ * ‖M‖ := by
  have hu (a b) (X : Obs d n) : ‖loc i (eu a b) * X‖ ≤ ‖X‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le _ _)))
  refine (hu _ _ _).trans ((hu _ _ _).trans ?_)
  rw [vertexMoment_apply]
  exact (norm_ptrA _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_register _).trans (entry_commutator R _ _ _ _)) (norm_nonneg _)))

theorem trace_bound (R : Gate α d) (hm : VertexOff V i M) :
    ‖ptrA (vertexDelta R i M)‖ ≤
      (d:ℝ)^4 * (‖adM (R.Rg (0 : Fin 2)) (R.Rg 1)‖ * ‖M‖) := by
  rw [trace_expansion R hm,norm_neg]
  refine (norm_sum_le_of_le _ (fun p _ => norm_sum_le_of_le _ fun q _ =>
    trace_term_bound R i M p q)).trans_eq ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

theorem traced (V : Rep G (Fin d)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Rep G α) (R : Gate α d) (t u : ℝ),
      0 ≤ t → (∀ a, ‖A.T a‖ ≤ t) → u ≠ 0 → GateAt A V u R.R → C*t ≤ |u| →
      ∀ {n : ℕ} (i : Fin n) (M : Joint α d n), VertexOff V i M →
        ‖ptrA (vertexDelta R i M)‖ ≤ (C*t/u^2)*‖M‖ := by
  obtain ⟨C,hC,h⟩ := commutation V
  let D := max C ((d:ℝ)^4*C)
  have hd : C ≤ D := le_max_left _ _
  refine ⟨D,hC.trans hd,?_⟩
  intro α _ _ _ A R t u ht hA hu hR hs n i M hm
  have hc := h α A R t u ht hA hu hR ((mul_le_mul_of_nonneg_right hd ht).trans hs)
    (0 : Fin 2) 1 (by decide)
  refine (trace_bound R hm).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (d:ℝ)^4)).trans ?_
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    (sq_nonneg _)

end Kpz.ThermalVertex
