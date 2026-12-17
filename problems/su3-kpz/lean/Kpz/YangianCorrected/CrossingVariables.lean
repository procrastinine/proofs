import Kpz.YangianCorrected.LocalTest

/-!
# Independent variables at well separated cuts

Every correction encounters at most one selected cut. Assign the
corresponding variable to that correction and use coefficient one
for the terms not meeting any of the selected cuts.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

def cutAt (r j : ℕ) (a : Fin (2*p)) := j-a.val*r

variable {j : ℕ}

lemma cuts_between (a : Fin (2*p)) : j-2*p*r ≤ cutAt r j a ∧ cutAt r j a ≤ j := by
  have hh := Nat.mul_le_mul_right r a.isLt.le
  unfold cutAt
  omega

def varyAcross (F : Family ι (Mat α)) (r j : ℕ) (v : Fin (2*p) → ℂ) (i : ι) : ℂ := by
  classical
  exact if h : ∃ a : Fin (2*p), F.lo i < cutAt r j a ∧ cutAt r j a < F.hi i
    then v h.choose else 1

lemma at_physical (F : Family ι (Mat α)) (r j : ℕ) :
    F.varyAcross r j (fun _ : Fin (2*p) => 1) = fun _ => 1 := by
  funext i
  unfold varyAcross
  split <;> rfl

lemma varyAcross_bound {v : Fin (2*p) → ℂ} (hs : 0 < s) (hv : ∀ a, ‖v a‖ ≤ Real.sqrt s)
    (i : ι) : ‖F.varyAcross r j v i‖ ≤ Real.sqrt s := by
  unfold varyAcross
  split
  · exact hv _
  · rw [norm_one]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hs)

lemma varying_differentiable (F : Family ι (Mat α)) (r j : ℕ)
    (v : Fin (2*p) → ℂ) (a : Fin (2*p)) (i : ι) :
    Differentiable ℂ (fun z => F.varyAcross r j (Function.update v a z) i) := by
  unfold varyAcross
  by_cases h : ∃ u : Fin (2*p), F.lo i < cutAt r j u ∧ cutAt r j u < F.hi i
  · simp only [dite_eq_left h]
    by_cases he : h.choose = a
    · simp [he]
    · simp [Function.update_of_ne he]
  · simp [h]

lemma Tested.crossing (h : F.Tested t r)
    (a : Fin (2*p)) (v : Fin (2*p) → ℂ) (hv : v a = 0)
    (i : ι) (hi : i ∈ t) (hl : F.lo i < cutAt r j a) (hr : cutAt r j a < F.hi i) :
    F.varyAcross r j v i = 0 := by
  have he : ∃ u : Fin (2*p), F.lo i < cutAt r j u ∧ cutAt r j u < F.hi i := ⟨a,hl,hr⟩
  rw [varyAcross,dite_eq_left he]
  suffices h' : he.choose = a by rw [h',hv]
  obtain ⟨hl',hr'⟩ := he.choose_spec
  have hw := h.width i hi
  unfold cutAt at *
  by_contra hca
  rcases lt_or_gt_of_ne hca with h|h
  · have h' := Nat.mul_le_mul_right r (Nat.succ_le_of_lt (Fin.lt_def.mp h))
    rw [Nat.succ_mul] at h'
    omega
  · have h' := Nat.mul_le_mul_right r (Nat.succ_le_of_lt (Fin.lt_def.mp h))
    rw [Nat.succ_mul] at h'
    omega

end Cartesian.Family
end Kpz.Yangian.Corrected
