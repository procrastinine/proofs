module

public import Squeezing.WaveQuantumMoments

@[expose] public section

/-!
# Incident weights for a sum of interactions
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


variable {T : Type*} [Ring T] [Algebra ℂ T]
variable {ι κ α : Type*} {P Q C B : ℝ} {k : ℕ}

def action : List T → T →ₗ[ℂ] T
  | [] => LinearMap.id
  | x::xs => (action xs).comp (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x)

theorem action_apply (xs : List T) (V : T) : action xs V = nested xs V := by
  induction xs generalizing V with
  | nil => rfl
  | cons x xs ih => exact ih (bracket x V)

variable [Fintype α]

def mix (L : α → T) (a : ι → α → ℂ) (i : ι) := ∑ j, a i j • L j

theorem superpose (p : Seminorm ℂ T) (L : α → T) (a : ι → α → ℂ) (V W : T)
    (hp : 0 ≤ P) (hc : 0 ≤ C) (ha : ∀ i, ∑ j, ‖a i j‖ ≤ P)
    (xs : List ι) (h : ∀ ys : List α, ys.length = xs.length → p (nested (ys.map L) V*W) ≤ C) :
    p (nested (xs.map (mix L a)) V*W) ≤ P^xs.length*C := by
  induction xs generalizing V with
  | nil => simpa [nested] using h [] rfl
  | cons i xs ih =>
    let f := ((LinearMap.mulRight ℂ W).comp (action (xs.map (mix L a)))).comp
      (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V)
    have he (v : T) : f v = nested (xs.map (mix L a)) (bracket v V)*W := by
      change action _ (v*V-V*v)*W = _
      rw [action_apply]
      rfl
    rw [List.map_cons,nested,←he,mix,map_sum]
    apply (map_sum_le_sum p _ _).trans
    calc
      _ ≤ ∑ j, ‖a i j‖*(P^xs.length*C) := by
        apply sum_le_sum
        intro j _
        rw [map_smul,map_smul_eq_mul,he]
        exact mul_le_mul_of_nonneg_left (ih _ (fun ys hy => h (j::ys) (by simp [hy])))
          (norm_nonneg _)
      _ ≤ _ := by
        rw [←sum_mul,List.length_cons,pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha i) (by positivity)

variable [Fintype κ]

/-- Commuting with one letter makes the bond sum local. A disjoint
bond has zero cost in this hypothesis. -/
structure Incident (p : Seminorm ℂ T) (L : α → T) (V : κ → T)
    (cost : α → κ → ℝ) (k : ℕ) (B Q : ℝ) : Prop where
  positive : 0 ≤ B
  rate : 0 ≤ Q
  rows : ∀ i, ∑ e, cost i e ≤ B
  local_bound : ∀ i e, ∀ xs : List α, xs.length < k → ∀ W : T,
    p (nested (xs.map L) (bracket (L i) (V e))*W) ≤ cost i e*Q^(xs.length+1)*p W

variable {p : Seminorm ℂ T} {L : α → T} {V : κ → T} {cost : α → κ → ℝ}

omit [Fintype α] in
theorem Incident.total (h : Incident p L V cost k B Q)
    (ys : List α) (h0 : 0 < ys.length) (hk : ys.length ≤ k) (W : T) :
    p (nested (ys.map L) (∑ e, V e)*W) ≤ B*Q^ys.length*p W := by
  cases ys with
  | nil => simp at h0
  | cons i xs =>
    rw [List.map_cons,List.length_cons,←action_apply,←LinearMap.mulRight_apply ℂ W]
    rw [map_sum,map_sum]
    apply (map_sum_le_sum p _ _).trans
    simp only [LinearMap.mulRight_apply,action_apply,nested]
    rw [List.length_cons] at hk
    apply (sum_le_sum (fun e _ => h.local_bound i e xs hk W)).trans
    rw [←sum_mul,←sum_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.rows i)
      (pow_nonneg h.rate _)) (apply_nonneg _ _)

theorem Incident.mixed (h : Incident p L V cost k B Q) (a : ι → α → ℂ)
    (hp : 0 ≤ P) (ha : ∀ i, ∑ j, ‖a i j‖ ≤ P)
    (xs : List ι) (h0 : 0 < xs.length) (hk : xs.length ≤ k) (W : T) :
    p (nested (xs.map (mix L a)) (∑ e, V e)*W) ≤ B*(P*Q)^xs.length*p W := by
  have hc := mul_nonneg (mul_nonneg h.positive (pow_nonneg h.rate xs.length)) (apply_nonneg p W)
  apply (superpose p L a _ W hp hc ha xs (fun ys hy => by
    rw [←hy]
    exact h.total _ (by omega) (by omega) _)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

end Squeezing.WaveQuantum
