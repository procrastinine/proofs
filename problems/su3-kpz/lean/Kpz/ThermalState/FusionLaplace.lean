import Kpz.ThermalState.FusionMean

/-!
# Lifting a meromorphic identity to the exact Laurent difference equation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def weighted (X : Layers d) : Layers d :=
  fun n a => (1-(base (a,n):ℂ)) • X n a

lemma step_weighted (X : Layers d) (n : ℕ) (a : Jet.Plane d) :
    step d n (weighted X n) a = Z (X n a) - ∑ b ∈ adjacent a, (base (b,n):ℂ) • X n b := by
  have h (b : Jet.Plane d) (Y : Atoms) :
      (size d n:ℂ)⁻¹ • ((amplitude b:ℂ) • ((1-(base (b,n):ℂ)) • Y)) =
        (base (b,n):ℂ) • Y := by
    rw [smul_smul,smul_smul,base_odds]
  simp only [step,LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    across_apply,lateral_apply,weighted,map_smul,smul_sub,Finset.smul_sum,h]
  rw [← add_sub_assoc,← add_smul]
  simp

lemma equation_weighted (X : Layers d) (n : ℕ) (a : Jet.Plane d) :
    equation d (weighted X) n a =
      Z (X n a) - (if n = 0 then 0 else weighted X (n-1) a) -
        weighted X (n+1) a - ∑ b ∈ adjacent a, (base (b,n):ℂ) • X n b := by
  simp only [equation_apply,Pi.sub_apply,step_weighted]
  have hp : prior d n (weighted X) a = if n = 0 then 0 else weighted X (n-1) a := by
    cases n <;> simp [prior_zero,prior_succ]
  rw [hp];abel

variable {X : Layers d} {M : Means} {b m : ℕ}

structure LaplaceData (X : Layers d) (M : Means) (b m : ℕ) : Prop where
  supports : ∀ n a, Supported (X n a) 1
  first : ∀ n a, X n a 1 = if a.val+1 = b ∧ n+1 = m then 1 else 0
  realizes : ∀ (z : ℂ), z.re ≠ 0 → ∀ n a, read z (X n a) = fromMeans d M (a,n) z

namespace LaplaceData

variable (h : LaplaceData X M b m)

include h

lemma bounded : BoundedBelow (weighted X) :=
  ⟨1,fun n a => (h.supports n a).smul _⟩

lemma shifts (n : ℕ) (a : Jet.Plane d) :
    Supported (equation d (weighted X) n a - Z (X n a)) 1 := by
  have hp : Supported (if n = 0 then 0 else weighted X (n-1) a) 1 := by
    split
    · exact Supported.zero _
    · exact (h.supports _ _).smul _
  rw [equation_weighted,show ∀ x y z v : Atoms, x-y-z-v-x = (0-y)-z-v from
    fun x y z v => by abel]
  exact (((Supported.zero _).sub hp).sub ((h.supports _ _).smul _)).sub
    (Supported.sum fun b _ => (h.supports n b).smul _)

lemma bottom (n : ℕ) (a : Jet.Plane d) :
    equation d (weighted X) n a 0 = point d b m n a 0 := by
  have ht := h.shifts n a 0 zero_lt_one
  rw [Finsupp.sub_apply,sub_eq_zero,Z_apply,h.supports _ _ _ (by decide : 0-1 < (1:ℤ)),
    zero_add,zero_add,h.first] at ht
  rw [ht,point]
  split <;> simp [atom]

theorem solves (he : TraceRelation d M) : equation d (weighted X) = point d b m := by
  funext n a
  have h₀ : Supported (point d b m n a) 0 := by
    rw [point]
    split
    · exact Supported.atom le_rfl
    · exact Supported.zero _
  have hx : Supported (equation d (weighted X) n a) 0 := by
    have hs := ((h.shifts n a).mono (show (0:ℤ) ≤ 1 by decide)).add (h.supports n a).shift
    rwa [sub_add_cancel] at hs
  refine read_injective hx h₀ (h.bottom n a) ?_
  intro z hz
  have hr : read z (point d b m n a) = 0 := by
    rw [point]; split <;> simp [read_origin]
  have hi : read z (if n = 0 then 0 else weighted X (n-1) a) =
      if n = 0 then 0 else hField (fromMeans d M) (n-1) a z := by
    split
    · exact map_zero _
    · rw [weighted,map_smul,h.realizes _ hz];rfl
  rw [hr,equation_weighted,map_sub,map_sub,map_sub,hi,read_Z,
    h.realizes _ (by simpa [tip] using hz),h.realizes _ (by simpa [tip] using hz),he.green hz]
  simp only [map_sum,map_smul,weighted,h.realizes z hz,hField,smul_eq_mul]
  abel

end LaplaceData

end Kpz.ThermalState.Fusion
