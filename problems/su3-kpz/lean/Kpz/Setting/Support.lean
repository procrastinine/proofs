import Kpz.Setting.Basic

/-! Finite support and coordinate projections on the word Hilbert space. -/

noncomputable section

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace Kpz.Setting

variable {d : ℕ} [NeZero d]

/-- A bound for the support of a word. -/
def bd (w : Word d) : ℕ := w.support.sup fun x => x.natAbs

lemma natAbs_le_bd {w : Word d} {x : ℤ} (hx : x ∈ w.support) : x.natAbs ≤ bd w :=
  Finset.le_sup (f := fun x : ℤ => x.natAbs) hx

lemma suppIn_bd (w : Word d) {N : ℕ} (h : bd w ≤ N) : SuppIn (Iv (-(N : ℤ)) (2 * N + 1)) w := by
  intro x hx
  have := (natAbs_le_bd (Finset.mem_coe.1 hx)).trans h
  simp only [Iv, Set.mem_setOf_eq]; push_cast; omega

lemma single_mem_HL {Λ : Set ℤ} {w : Word d} (hw : SuppIn Λ w) (z : ℂ) :
    lp.single (E := fun _ : Word d => ℂ) 2 w z ∈ HL Λ := fun w' hw' => by
  have : w' ≠ w := fun e => hw' (e ▸ hw)
  exact lp.single_apply_ne (E := fun _ : Word d => ℂ) 2 w z this

/-- Pythagoras for a coordinate projection. -/
lemma norm_sq_EL (Λ : Set ℤ) (v : Hs d) : ‖v‖ ^ 2 = ‖EL Λ v‖ ^ 2 + ‖v - EL Λ v‖ ^ 2 := by
  have h0 : ⟪EL Λ v, v - EL Λ v⟫_ℂ = 0 := by
    refine inner_eq_zero_of _ _ fun w => ?_
    classical
    by_cases hw : SuppIn Λ w
    · right
      rw [lp.coeFn_sub, Pi.sub_apply, EL, cproj_apply_pos _ hw, sub_self]
    · left; rw [EL, cproj_apply_neg _ hw]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (EL Λ v) (v - EL Λ v) h0
  rw [add_sub_cancel] at this
  nlinarith [this]

lemma suppIn_box (w : Word d) {N : ℕ} (hN : bd w ≤ N) : SuppIn (Iv (-(N : ℤ)) (2 * N + 1)) w :=
  fun y hy => by
    have := natAbs_le_bd (Finset.mem_coe.1 hy)
    simp only [Iv, Set.mem_setOf_eq]; push_cast; omega

lemma norm_sub_EL_le {Λ : Set ℤ} {Z : Hs d} (hZ : Z ∈ HL Λ) (v : Hs d) :
    ‖v - EL Λ v‖ ≤ ‖v - Z‖ := by
  have e : v - EL Λ v = (v - Z) - EL Λ (v - Z) := by rw [map_sub, EL_of_mem hZ]; abel
  rw [e]
  have h := norm_sq_EL Λ (v - Z)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [h]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- `E_{[-N,N]} v → v`. -/
lemma tendsto_EL_box (v : Hs d) :
    Tendsto (fun N : ℕ => EL (Iv (-(N : ℤ)) (2 * N + 1)) v) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := lp.hasSum_single (E := fun _ : Word d => ℂ) (p := 2)
    (by norm_num : (2 : ENNReal) ≠ ⊤) v
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.1 hsum) ε hε
  refine ⟨F.sup bd, fun N hN => ?_⟩
  have hS : ∑ w ∈ F, lp.single 2 w (v w) ∈ HL (Iv (-(N : ℤ)) (2 * N + 1)) :=
    Submodule.sum_mem _ fun w hw =>
      single_mem_HL (suppIn_box w ((Finset.le_sup hw).trans hN)) _
  rw [dist_comm, dist_eq_norm]
  calc ‖v - EL (Iv (-(N : ℤ)) (2 * N + 1)) v‖ ≤ ‖v - ∑ w ∈ F, lp.single 2 w (v w)‖ :=
        norm_sub_EL_le hS v
    _ = dist (∑ w ∈ F, lp.single 2 w (v w)) v := by rw [dist_comm, dist_eq_norm]
    _ < ε := hF F le_rfl

end Kpz.Setting
