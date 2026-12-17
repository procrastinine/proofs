import Kpz.ThermalState.FusionDifference

/-!
# Uniqueness at the lowest Laurent degree
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def BoundedBelow (F : Layers d) := ∃ j, ∀ n a, Supported (F n a) j

variable {F G : Layers d}

namespace BoundedBelow

lemma add (h : BoundedBelow F) (g : BoundedBelow G) :
    BoundedBelow (F+G) := by
  obtain ⟨j,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨min j k,fun n a =>
    ((h n a).mono (min_le_left _ _)).add ((g n a).mono (min_le_right _ _))⟩

lemma sub (h : BoundedBelow F) (g : BoundedBelow G) :
    BoundedBelow (F-G) := by
  obtain ⟨j,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨min j k,fun n a =>
    ((h n a).mono (min_le_left _ _)).sub ((g n a).mono (min_le_right _ _))⟩

lemma smul (h : BoundedBelow F) (c : ℂ) : BoundedBelow (c • F) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,fun n a => (h n a).smul c⟩

lemma across (h : BoundedBelow F) : BoundedBelow (fun n => Fusion.across d (F n)) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j-1,fun n a => (h n a).shift⟩

lemma lateral (h : BoundedBelow F) : BoundedBelow (fun n => Fusion.lateral d (F n)) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j-1,fun n a => ((h n a).shift.smul _).sub
    (Supported.sum fun b _ => ((h n b).mono (by omega)).smul _)⟩

end BoundedBelow

lemma coefficient_step (x : Layer d) (j : ℤ) (h : ∀ a, Supported (x a) j)
    (n : ℕ) (a : Jet.Plane d) :
    step d n x a (j-1) = (1+(size d n:ℂ)⁻¹*amplitude a) * x a j := by
  have he : (∑ b ∈ adjacent a, (amplitude b:ℂ) • x b) (j-1) = 0 :=
    Supported.sum (s:=adjacent a) (f:=fun b => (amplitude b:ℂ) • x b)
      (fun b _ => (h b).smul _) _ (by omega)
  simp only [step,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    across_apply,lateral_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sub_apply,
    Z_apply,he,h a (j-1-1) (by omega),sub_add_cancel,zero_add,sub_zero,smul_eq_mul]
  ring

lemma coefficient_nonzero (a : Jet.Plane d) (n : ℕ) :
    1+(size d n:ℂ)⁻¹*amplitude a ≠ 0 := by
  have hh : 0 < 1+(size d n)⁻¹*amplitude a :=
    add_pos one_pos (mul_pos (inv_pos.mpr (size_pos d n))
      (zero_lt_one.trans_le (amplitude_one a)))
  exact_mod_cast hh.ne'

lemma kernel_next (he : equation d F = 0) (j : ℤ)
    (h : ∀ n a, Supported (F n a) j) :
    ∀ n a, Supported (F n a) (j+1) := by
  intro n a k hk
  by_cases hx : k < j
  · exact h _ _ _ hx
  have hm : Supported (prior d n F a) j := by
    cases n with
    | zero => rw [prior_zero,Pi.zero_apply];exact Supported.zero _
    | succ n => rw [prior_succ];exact h n a
  have ht := congrArg (fun Y : Layers d => Y n a (j-1)) he
  simp only [equation_apply,Pi.sub_apply,Finsupp.sub_apply,Pi.zero_apply,
    Finsupp.zero_apply,coefficient_step _ _ (h n),hm _ (by omega : j-1<j),
    h (n+1) a _ (by omega : j-1<j),sub_zero] at ht
  rw [show k = j by omega]
  exact (mul_eq_zero.mp ht).resolve_left (coefficient_nonzero a n)

theorem equation_unique (hf : BoundedBelow F) (hg : BoundedBelow G)
    (he : equation d F = equation d G) : F = G := by
  obtain ⟨j,hj⟩ := hf.sub hg
  have hz : equation d (F-G) = 0 := by rw [map_sub,he,sub_self]
  have ht (r : ℕ) : ∀ n a, Supported ((F-G) n a) (j+r) := by
    induction r with
    | zero => simpa using hj
    | succ r ih => rw [Nat.cast_succ,← add_assoc];exact kernel_next hz _ ih
  apply sub_eq_zero.mp
  funext n a
  apply Finsupp.ext
  intro k
  exact ht (k-j+1).toNat _ _ k (by omega)

end Kpz.ThermalState.Fusion
