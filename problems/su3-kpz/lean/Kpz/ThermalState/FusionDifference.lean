import Kpz.ThermalState.FusionResidue
import Kpz.ThermalState.FusionLattice

/-!
# Commuting width and height differences for physical sources
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


abbrev Layer (d : ℕ) := Jet.Plane d → Atoms
abbrev Layers (d : ℕ) := ℕ → Layer d

def adjacent (a : Jet.Plane d) :=
  Finset.univ.filter fun b : Jet.Plane d => b.val+1 = a.val ∨ a.val+1 = b.val

def size (d n : ℕ) : ℝ := ((n:ℝ)+1)*(n+1+d)

lemma size_pos (d n : ℕ) : 0 < size d n := by unfold size; positivity

lemma base_odds (a : Jet.Plane d) (n : ℕ) :
    ((size d n : ℂ)⁻¹ * amplitude a) * (1-base (a,n)) = base (a,n) := by
  have hm : base (a,n) = amplitude a / (size d n + amplitude a) := by
    unfold base branch width size amplitude
    dsimp
    ring_nf
  have hs := size_pos d n
  have ha : 0 < amplitude a := lt_of_lt_of_le zero_lt_one (amplitude_one _)
  rw [hm]
  norm_cast
  field_simp
  ring

def across (d : ℕ) : Layer d →ₗ[ℂ] Layer d where
  toFun f a := Z (f a)
  map_add' _ _ := funext fun _ => map_add Z _ _
  map_smul' _ _ := funext fun _ => map_smul Z _ _

def lateral (d : ℕ) : Layer d →ₗ[ℂ] Layer d where
  toFun f a := (amplitude a:ℂ) • Z (f a) -
    ∑ b ∈ adjacent a, (amplitude b:ℂ) • f b
  map_add' f g := by
    funext a
    simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    funext a
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sub,Finset.smul_sum]
    rw [smul_comm (amplitude a:ℂ)]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)

lemma across_apply (f : Layer d) (a : Jet.Plane d) : across d f a = Z (f a) := rfl

lemma lateral_apply (f : Layer d) (a : Jet.Plane d) :
    lateral d f a = (amplitude a:ℂ) • Z (f a) -
      ∑ b ∈ adjacent a, (amplitude b:ℂ) • f b := rfl

lemma lateral_across (f : Layer d) : lateral d (across d f) = across d (lateral d f) := by
  funext a
  simp only [across_apply,lateral_apply,map_sub,map_sum,map_smul]

def step (d n : ℕ) := across d + (size d n:ℂ)⁻¹ • lateral d

lemma step_lateral (f : Layer d) :
    step d n (lateral d f) = lateral d (step d n f) := by
  simp only [step,LinearMap.add_apply, LinearMap.smul_apply,map_add,map_smul,lateral_across]

lemma step_across (f : Layer d) :
    step d n (across d f) = across d (step d n f) := by
  simp only [step,LinearMap.add_apply, LinearMap.smul_apply,map_add,map_smul,lateral_across]

def prior (d n : ℕ) : Layers d →ₗ[ℂ] Layer d :=
  if n = 0 then 0 else LinearMap.proj (n-1)

lemma prior_zero (F : Layers d) : prior d 0 F = 0 := by simp [prior]

lemma prior_succ (F : Layers d) (n : ℕ) : prior d (n+1) F = F n := by simp [prior]

/-- The finite Laurent system, normalized by multiplying each rectangle
by the complement of its vertical probability. -/
def equation (d : ℕ) : Layers d →ₗ[ℂ] Layers d where
  toFun F n := step d n (F n) - prior d n F - F (n+1)
  map_add' f g := by
    funext n
    simp only [Pi.add_apply,map_add]
    abel
  map_smul' c f := by
    funext n
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sub]

lemma equation_apply (F : Layers d) (n : ℕ) :
    equation d F n = step d n (F n) - prior d n F - F (n+1) := rfl

lemma equation_comm {M : Layer d →ₗ[ℂ] Layer d}
    (h : ∀ n (f : Layer d), step d n (M f) = M (step d n f))
    (F : Layers d) :
    equation d (fun n => M (F n)) = fun n => M (equation d F n) := by
  funext n
  have hp : prior d n (fun r => M (F r)) = M (prior d n F) := by
    cases n <;> simp [prior_zero,prior_succ]
  rw [equation_apply,equation_apply,h,hp,map_sub,map_sub]

end Kpz.ThermalState.Fusion
