module

public import Quench.Potts.ArcGrid

/-!
# Convergence of a varying discrete angular trace

Every converging sequence of mesh points must give the corresponding
continuum value, including at the endpoints of the angular interval.
Compactness then bounds all cell errors at once.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Arc

open Filter Topology Real Set

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {F : ℝ → ℂ} {G : ∀ i, Fin (n i) → ℂ}

theorem node_uniform (hn : Tendsto n l atTop) (hc : Continuous F)
    (h : ∀ v : Ultrafilter ι, (v : Filter ι) ≤ l → ∀ z : ∀ i, Fin (n i), ∀ x : ℝ,
      Tendsto (fun i => node (n i) (z i).val) v (𝓝 x) →
        Tendsto (fun i => G i (z i)) v (𝓝 (F x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a : Fin (n i), ∀ τ ∈ Icc (node (n i) a.val) (node (n i) (a.val+1)),
      ‖F τ - G i a‖ ≤ ε := by
  by_contra hh
  obtain ⟨v,hv⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp (not_eventually.mp hh))
  obtain ⟨hl,hv'⟩ := le_inf_iff.mp hv
  have hx := le_principal_iff.mp hv'
  simp only [not_forall,not_le,exists_prop] at hx
  have hs (i) : ∃ (a : Fin (n i)) (τ : ℝ),
      τ ∈ Icc (node (n i) a.val) (node (n i) (a.val+1)) ∧
        ((∃ (b : Fin (n i)) (σ : ℝ), σ ∈ Icc (node (n i) b.val) (node (n i) (b.val+1)) ∧
        ε < ‖F σ - G i b‖) → ε < ‖F τ - G i a‖) := by
    by_cases hb : ∃ (b : Fin (n i)) (σ : ℝ),
        σ ∈ Icc (node (n i) b.val) (node (n i) (b.val+1)) ∧ ε < ‖F σ - G i b‖
    · obtain ⟨a,τ,ha,ht⟩ := hb
      exact ⟨a,τ,ha,fun _ => ht⟩
    exact ⟨0,node (n i) 0,⟨le_rfl,node_le _⟩,fun h' => (hb h').elim⟩
  choose z τ hτ he using hs
  have ht : (↑(v.map τ) : Filter ℝ) ≤ 𝓟 (Icc 0 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    change ∀ᶠ i in v, τ i ∈ Icc (0:ℝ) 1
    exact Eventually.of_forall fun i => ⟨(node_mem (z i).isLt.le).1.trans (hτ i).1,
      (hτ i).2.trans (node_mem (z i).isLt).2⟩
  obtain ⟨x,_,ht'⟩ := isCompact_Icc.ultrafilter_le_nhds _ ht
  rw [Ultrafilter.coe_map] at ht'
  have hu : Tendsto τ v (𝓝 x) := ht'
  have hz : Tendsto (fun i => node (n i) (z i).val) v (𝓝 x) := by
    have hd := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (hn.mono_left hl))
    have hd' := hu.sub hd
    rw [sub_zero] at hd'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd' hu (fun i => ?_) (fun i => (hτ i).1)
    exact sub_le_iff_le_add.mpr ((hτ i).2.trans_eq (node_add _))
  have hd := (((hc.tendsto x).comp hu).sub (h v hl z x hz)).norm
  rw [sub_self,norm_zero] at hd
  obtain ⟨i,hi,hb⟩ := ((hd.eventually (gt_mem_nhds hε)).and hx).exists
  exact (he i hb).not_ge hi.le

theorem node_limit (hn : Tendsto n l atTop) (hc : Continuous F)
    (h : ∀ v : Ultrafilter ι, (v : Filter ι) ≤ l → ∀ z : ∀ i, Fin (n i), ∀ x : ℝ,
      Tendsto (fun i => node (n i) (z i).val) v (𝓝 x) →
        Tendsto (fun i => G i (z i)) v (𝓝 (F x))) :
    Tendsto (fun i => (n i:ℂ)⁻¹ * ∑ j, G i j) l (𝓝 (∫ τ in (0:ℝ)..1, F τ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [node_uniform hn hc h (half_pos hε)] with i hi
  have hm : (0:ℝ) < n i := by exact_mod_cast NeZero.pos _
  have h₁ := interval_grid F (G i) (fun _ => ε/2) (hc.intervalIntegrable _ _) hi
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hm.ne'] at h₁
  rw [dist_comm,dist_eq_norm]
  exact h₁.trans_lt (half_lt_self hε)

end Quench.Potts.Arc
