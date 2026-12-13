module

public import Mbl.Heisenberg.Preparation.Counting
public import Mbl.Heisenberg.Preparation.Translations

/-!
# Density of regular reference points in the common field mesh
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {v x y : Sample}
    (P : CoreProblem u I M J) (h : Size u r J) (m : Mesh u r)

abbrev Label (J : Finset ℤ) := ↥J → ℕ

def label (m : Mesh u r) (J : Finset ℤ) (x : Sample) : Label J := fun z => m.bin (x z)

lemma label_eq (he : m.same J x y) : label m J x = label m J y :=
  funext fun z => he z z.property

lemma same_label (he : label m J x = label m J y) : m.same J x y :=
  fun z hz => congrFun he ⟨z,hz⟩

lemma label_measurable (J : Finset ℤ) :
    Measurable[localSpace field J] (label m J) := by
  let _ : MeasurableSpace Sample := localSpace field J
  refine Measurable.of_eval fun i => m.measurable.comp
    (show Measurable fun x : Sample => x i.val from ?_)
  exact fun E hE => site_le_local (σ := field) (s := (J:Set ℤ)) i.property _ ⟨E,hE,rfl⟩

def Usable (m : Mesh u r) (v : Sample) (l : Label J) : Prop :=
  ∃ y ∈ P.active, label m J y = l ∧ P.Good r v y

def fault (m : Mesh u r) (v : Sample) : Set Sample :=
  P.active ∩ (label m J ⁻¹' {l | ¬ P.Usable m v l})

lemma fault_measurable (v : Sample) : MeasurableSet[localSpace field J] (P.fault m v) :=
  P.measurable.inter ((Set.to_countable {l | ¬ P.Usable m v l}).measurableSet.preimage
    (label_measurable m J))

lemma usable_of_not_fault (hx : x ∈ P.active) (hn : x ∉ P.fault m v) :
    P.Usable m v (label m J x) :=
  Classical.byContradiction fun hh => hn ⟨hx,hh⟩

include h

lemma shift_small (hv : Unit J v) (j : Node u r) (z : ℤ) (hz : z ∈ J) :
    |shiftBy u v (grid j) z| ≤ 1 := by
  rw [shiftBy,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hv _ hz)).trans
    ((shift_le h (line_radius h (grid_abs j))).trans (h.zunit (by decide)))

lemma translation_cost :
    2^J.card * u^(3:ℤ) / (Fintype.card (Node u r):ℝ) ≤ u^(-200*(r:ℤ)) := by
  rw [Fintype.card_fin,div_le_iff₀ (by exact_mod_cast trials_pos h : 0 < (trials u r:ℝ))]
  refine (h.raise h.count (by decide : (3:ℤ) < 4)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (h.zpos _).le)
  rw [← zpow_natCast u (256*r),← zpow_add₀ h.pos.ne']
  exact h.zle (by have := h.rank; omega)

include P in
lemma crowding_cost :
    (4^I.card * u^(-300:ℤ))^r ≤ u^(-200*(r:ℤ)) := by
  have hd := h.dim_le P.left_subset
  rw [dimension] at hd
  have hp : (4:ℝ)^I.card ≤ u^(2:ℤ) := by
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm,pow_mul,zpow_ofNat]
    exact pow_le_pow_left₀ (by positivity) hd _
  exact pow_lift (mul_nonneg (by positivity) (h.zpos _).le)
    (h.mult (h.zpos _).le hp le_rfl (by decide)) _

/-- The estimate holds for every locally measurable subset of the
failure event. In particular we need no measurable choice of the
reference point or of the group that detected the failure. -/
theorem density (hv : Direction u I J v) {F : Set Sample}
    (hm : MeasurableSet[localSpace field J] F)
    (hf : ∀ x ∈ F, x ∈ P.active ∧ ¬ P.Good r v x) :
    LocalUpper field disorder J F (u^(100*r))⁻¹ := by
  let E := Cluster.crowded I r (u^(-300:ℤ))
  have hE : MeasurableSet[localSpace field J] E :=
    localSpace_mono (coe_subset.mpr P.left_subset) _ (Cluster.crowded_measurable _ _ _)
  have ht : Nonempty (Node u r) := ⟨⟨0,trials_pos h⟩⟩
  have h₁ : LocalUpper field disorder J (F \ E) (u^(-200*(r:ℤ))) := by
    refine (Translates.upper (hm.diff hE) (fun j : Node u r => shiftBy u v (grid j))
      (shift_small h hv.1) (K := u^(3:ℤ)) ?_).mono (translation_cost h)
    intro ω S hs
    exact P.count_failed h ω hv S fun j hj =>
      ⟨(hf _ (hs j hj).1).1,(hf _ (hs j hj).1).2,(hs j hj).2⟩
  have h₂ := (Cluster.crowded_upper I r (h.zpos (-300)).le).mono (P.crowding_cost h)
  intro V hV
  have hc : F ∩ V ⊆ (F \ E) ∩ V ∪ E ∩ V := by
    intro x hx
    by_cases h : x ∈ E
    · exact Or.inr ⟨h,hx.2⟩
    exact Or.inl ⟨⟨hx.1,h⟩,hx.2⟩
  have hb := h₂ V (localSpace_mono (Set.compl_subset_compl.mpr
    (coe_subset.mpr P.left_subset)) V hV)
  refine (measureReal_mono hc).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h₁ V hV) hb).trans ?_))
  rw [← add_mul,← zpow_natCast u (100*r),← zpow_neg]
  exact mul_le_mul_of_nonneg_right ((h.add le_rfl le_rfl).trans
    (h.zle (by have := h.rank; omega))) measureReal_nonneg

theorem fault_bound (hv : Direction u I J v) :
    LocalUpper field disorder J (P.fault m v) (u^(100*r))⁻¹ :=
  P.density h hv (P.fault_measurable m v) fun x hx =>
    ⟨hx.1,fun hg => hx.2 ⟨x,hx.1,rfl,hg⟩⟩

end CoreProblem

end Rotation

end Mbl.Heisenberg
