import Kpz.ThermalState.FusionUnique

/-!
# How the two differences act on a point source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- The physical arguments b and m here are counted from one. A source
on one of the boundary lines vanishes. -/
def point (d b m : ℕ) : Layers d :=
  fun n a => if a.val+1=b ∧ n+1=m then atom 0 else 0

lemma point_zero_width (d b : ℕ) : point d b 0 = 0 := by
  funext n a; simp [point]

lemma point_zero_height (d m : ℕ) : point d 0 m = 0 := by
  funext n a; simp [point]

lemma point_bounded (d b m : ℕ) : BoundedBelow (point d b m) := by
  refine ⟨0,fun n a => ?_⟩
  rw [point]
  split
  · exact Supported.atom le_rfl
  exact Supported.zero _

def each {d : ℕ} (M : Layer d →ₗ[ℂ] Layer d) : Layers d →ₗ[ℂ] Layers d where
  toFun F n := M (F n)
  map_add' f g := funext fun i => map_add M (f i) (g i)
  map_smul' c f := funext fun i => map_smul M c (f i)

lemma each_apply (M : Layer d →ₗ[ℂ] Layer d) (F : Layers d) (n : ℕ) :
    each M F n = M (F n) := rfl

lemma across_equation (F : Layers d) :
    equation d (each (across d) F) = each (across d) (equation d F) :=
  equation_comm (fun _ _ => step_across _) F

lemma lateral_equation (F : Layers d) :
    equation d (each (lateral d) F) = each (lateral d) (equation d F) :=
  equation_comm (fun _ _ => step_lateral _) F

lemma adjacent_point (a b : Jet.Plane d) (n m : ℕ) :
    (∑ c ∈ adjacent a, (amplitude c:ℂ) • point d (b.val+1) m n c) =
      (amplitude b:ℂ) • (point d b.val m n a + point d (b.val+2) m n a) := by
  by_cases hb : b ∈ adjacent a
  · rw [Finset.sum_eq_single b]
    · have he : b.val+1 = a.val ∨ a.val+1 = b.val := (Finset.mem_filter.mp hb).2
      rcases he with he|he
      · simp [point,show a.val+1=b.val+2 by omega]
      · simp [point,he]
    · intro c _ hc
      simp [point,show c.val ≠ b.val from fun he => hc (Fin.ext he)]
    · exact fun hn => (hn hb).elim
  · have he : ¬(b.val+1 = a.val ∨ a.val+1 = b.val) :=
      fun hx => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    rw [Finset.sum_eq_zero]
    · simp [point,show a.val ≠ b.val+1 by omega,show a.val+1 ≠ b.val by omega]
    · intro c hc
      have hn : c.val ≠ b.val := fun hx => hb ((Fin.ext hx : c = b) ▸ hc)
      simp [point,hn]

lemma point_height (b : Jet.Plane d) (m : ℕ) :
    each (across d) (point d (b.val+1) m) -
      (amplitude b:ℂ)⁻¹ • each (lateral d) (point d (b.val+1) m) =
      point d b.val m + point d (b.val+2) m := by
  funext n a
  simp only [Pi.sub_apply,Pi.smul_apply,each_apply,across_apply,lateral_apply,
    adjacent_point]
  have he : (amplitude a:ℂ) • Z (point d (b.val+1) m n a) =
      (amplitude b:ℂ) • Z (point d (b.val+1) m n a) := by
    by_cases h : a = b
    · rw [h]
    simp [point,show a.val ≠ b.val from fun he => h (Fin.ext he)]
  have hn : (amplitude b:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (amplitude_one b)).ne'
  simp only [he,smul_sub,inv_smul_smul₀ hn,Pi.add_apply]
  abel

lemma point_width (b m : ℕ) :
    each (across d) (point d b (m+1)) +
      (size d m:ℂ)⁻¹ • each (lateral d) (point d b (m+1)) -
      equation d (point d b (m+1)) = point d b m + point d b (m+2) := by
  funext n
  have hh : step d m (point d b (m+1) n) = step d n (point d b (m+1) n) := by
    by_cases hm : n = m
    · rw [hm]
    have hp : point d b (m+1) n = 0 := by funext a; simp [point,hm]
    rw [hp,map_zero,map_zero]
  change step d m (point d b (m+1) n) - equation d (point d b (m+1)) n = _
  rw [hh,equation_apply]
  have h₁ : prior d n (point d b (m+1)) = point d b (m+2) n := by
    cases n with
    | zero => funext a;simp [point,prior_zero]
    | succ n => funext a; simp [point,prior_succ]
  have h₂ : point d b (m+1) (n+1) = point d b m n := by funext a; simp [point]
  rw [h₁,h₂,Pi.add_apply]
  abel

end Kpz.ThermalState.Fusion
