module

public import Quench.Potts.Columns.ArcBound

/-!
# Existence of released spin readings for summable fields
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}

open Kubo Protocol
open scoped Matrix.Norms.Operator
variable {s r F M ε : ℝ} {u g h : ℤ → C → ℝ} {v : ℤ → ℝ}

variable [Nonempty C]

theorem finite_signal (hβ : 0 ≤ β) (hu : Supported (fun _ => 1) u k)
    (hg : Supported (fun _ => 0) g p) (t : ℝ) :
    HasLimit atTop (fun n => signal β (cutField u n) (cutField g n) t) := by
  let v (j : ℤ) := ∑ i, |g j i|
  have hh (j : ℤ) : 0 ≤ v j := sum_nonneg (fun _ _ => abs_nonneg _)
  have hv : Summable v := by
    refine summable_of_ne_finset_zero (s := Icc (-(p:ℤ)) (p:ℤ)) fun j hj => ?_
    rw [mem_Icc] at hj
    simp [v,hg j (by omega)]
  have he (j : ℤ) (i : C) : |g j i| ≤ v j :=
    single_le_sum (f := fun a => |g j a|) (fun _ _ => abs_nonneg _) (mem_univ _)
  obtain ⟨F,hF,h₁⟩ := local_detector hu
  have hM : 0 < (∑' j, v j)+1 := add_pos_of_nonneg_of_pos (tsum_nonneg hh) one_pos
  refine free_limit (I := fun n => Fin n → C) (X := fun n => base C n β) (Y := fun n => bias β (cutField g n))
    (D := fun n => detector (cutField u n)) (fun n => base_hermitian _ _ _)
    (fun n => bias_hermitian _ _)
    (.of_forall fun n => bias_factor β hM (fun x =>
      (sample_field hv hh he x).trans (le_add_of_nonneg_right zero_le_one)))
    (.of_forall h₁) ?_ t
  intro r hr h₂ s hs
  have h₃ : Supported (fun _ => 1) u (max k p) := fun j hj =>
    hu j ((le_max_left k p).trans_lt hj)
  have h₄ : Supported (fun _ => 0) g (max k p) := fun j hj =>
    hg j ((le_max_right k p).trans_lt hj)
  obtain ⟨x,hx⟩ := finite_block (mul_nonneg (by linarith [(abs_lt.mp hs).1] : 0 ≤ r+s) hβ)
    (mul_nonneg (sub_nonneg.mpr h₂) hβ)
    (mul_nonneg (sub_nonneg.mpr (abs_lt.mp hs).2.le) hβ) (1-2*r) h₃ h₄
  exact ⟨x,((Complex.continuous_ofReal.tendsto x).comp hx).congr
    (fun n => (arc_reading β _ _ _ _).symm)⟩

/-- Every absolutely summable real field gives a thermodynamic limit. The
detector can be a product of signed spins on any fixed finite set. -/
theorem signal_limit (hβ : 0 ≤ β) (hu : Supported (fun _ => 1) u k)
    (hv : Summable v) (h : ∀ j, 0 ≤ v j) (hg : ∀ j i, |g j i| ≤ v j) (t : ℝ) :
    HasLimit atTop (fun n => signal β (cutField u n) (cutField g n) t) := by
  obtain ⟨F,hF,h₁⟩ := local_detector hu
  let M := (∑' j, v j)+1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (tsum_nonneg h) one_pos
  have hm : ∑' j, v j ≤ M := le_add_of_nonneg_right zero_le_one
  refine approximate_limit fun δ hδ => ?_
  let ε := δ / (F*Real.exp M)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨g',p,hp,h₂,h₃⟩ := truncate hv h hg hε
  refine ⟨_,finite_signal hβ hu hp t,.of_forall fun n => ?_⟩
  have he := free_diff (base_hermitian C n β) (bias_hermitian β (cutField g n))
    (bias_hermitian β (cutField g' n))
    (bias_factor β hM (fun x => (sample_field hv h hg x).trans hm))
    (bias_factor β hM (fun x => (sample_field hv h h₂ x).trans hm))
    (bias_diff β hε (h₃ n)) (h₁ n) (z := Complex.I*t) (by simp)
  exact he.trans_eq (by rw [mul_assoc,div_mul_cancel₀ _ (by positivity)])

theorem ratio_floor (β : ℝ) (hv : Summable v) (h : ∀ j, 0 ≤ v j)
    (hg : ∀ j i, |g j i| ≤ v j) (n : ℕ) :
    Real.exp (-((∑' j, v j)+1)) ≤
      (signal β (cutField (fun _ _ => 1) n) (cutField g n) 0).re := by
  have hM : 0 < (∑' j, v j)+1 := add_pos_of_nonneg_of_pos (tsum_nonneg h) one_pos
  have ha := base_hermitian C n β
  have hh := partition_floor ha ((bias_hermitian β (cutField g n)).sub ha)
    (bias_factor β hM (fun x => (sample_field hv h hg x).trans (le_add_of_nonneg_right zero_le_one)))
  rw [add_sub_cancel] at hh
  have he : detector (cutField (fun _ (_ : C) => 1) n) = 1 := by
    rw [detector]
    change embed (Fin n → C) (probe (fun _ _ => 1)) = 1
    rw [probe_one,map_one]
  rw [signal,freeReading,he,Complex.ofReal_zero,mul_zero,motion_zero,one_mul,
    Complex.div_ofReal_re,le_div_iff₀ (massTrace_pos ha)]
  exact hh

end Quench.Potts.Spatial.Arcs
end
