module

public import Mbl.Heisenberg.Model
public import Mbl.Memory.ProductRecursion

/-!
# Denominators for a Heisenberg exchange

We separate the longitudinal field from the exchange. A gap for the
field energies on a set of sites controls every transition supported
there in every larger volume, independently of the exterior fields.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator

def energy (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (s : Config Λ) : ℝ :=
  ∑ i : ↥Λ, W * ω i / 2 * Ising.spin i s

def bonds (Λ : Finset ℤ) : Op Λ := ∑ i ∈ Λ, exchange Λ i

/-- A condition involving just the fields in I. -/
def Clean (I : Finset ℤ) (W δ : ℝ) (ω : ℤ → ℝ) : Prop :=
  ∀ s r : Config I, s ≠ r → δ ≤ |energy I W ω s - energy I W ω r|

/-- An ambient volume may contain other sites of arbitrary field strength. -/
abbrev sites (Λ I : Finset ℤ) : Finset ↥Λ :=
  univ.filter (fun i : ↥Λ => i.val ∈ I)

variable {Λ I J : Finset ℤ} {W δ : ℝ} {ω : ℤ → ℝ}

lemma mem_sites {i : ↥Λ} : i ∈ sites Λ I ↔ i.val ∈ I := by simp [sites]

theorem H_split (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) :
    H Λ W ω = realDiag (energy Λ W ω) + bonds Λ := by
  rw [H, sum_add_distrib, add_comm, bonds]
  congr 1
  rw [← sum_coe_sort]
  ext s r
  rw [Matrix.sum_apply]
  by_cases h : s = r
  · subst r
    simp [Z, Subtype.property, Ising.siteZ, realDiag, energy, Complex.ofReal_sum]
  · simp [Z, Subtype.property, Ising.siteZ, realDiag, h]

theorem energy_influence (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (S : Finset ↥Λ) :
    Ising.Influence (σ := fun _ : ↥Λ => Bool) (energy Λ W ω) S S := by
  intro s r hsr u v huv hsu hrv
  rw [energy, energy, energy, energy, ← sum_sub_distrib, ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [Ising.spin, hsu i hi, hrv i hi]
  · simp only [Ising.spin, hsr i hi, huv i hi, sub_self]

/-- Restrict a spin configuration along an inclusion of volumes. -/
def restrict (h : I ⊆ Λ) (x : Config Λ) : Config I := fun i => x ⟨i.val,h i.property⟩

theorem energy_difference (h : I ⊆ Λ) {x y : Config Λ}
    (hxy : Ising.Outside (σ := fun _ : ↥Λ => Bool) (sites Λ I) x y) (W : ℝ) (ω : ℤ → ℝ) :
    energy I W ω (restrict h x) - energy I W ω (restrict h y) =
      energy Λ W ω x - energy Λ W ω y := by
  let f := fun i : ↥Λ => W * ω i / 2 * Ising.spin i x - W * ω i / 2 * Ising.spin i y
  rw [energy, energy, energy, energy, ← sum_sub_distrib, ← sum_sub_distrib]
  have hsub : ∑ i ∈ sites Λ I, f i = ∑ i, f i := by
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    simp only [f, Ising.spin, hxy i hi, sub_self]
  refine Eq.trans ?_ hsub
  refine Finset.sum_bij (fun (i : ↥I) _ => (⟨i.val,h i.property⟩ : ↥Λ))
    (fun i _ => mem_sites.mpr i.property) (fun a _ b _ he => Subtype.ext (congrArg (fun i : ↥Λ => i.val) he))
    (fun i hi => ⟨⟨i.val,mem_sites.mp hi⟩, mem_univ _, rfl⟩) ?_
  intro i _
  rfl

theorem Clean.gap (hg : Clean I W δ ω) (h : I ⊆ Λ) :
    Ising.Gap (σ := fun _ : ↥Λ => Bool) (energy Λ W ω) (sites Λ I) δ := by
  intro x y hne hxy
  rw [← energy_difference h hxy]
  refine hg _ _ fun he => hne ?_
  funext i
  by_cases hi : i.val ∈ I
  · exact congrFun he ⟨i.val,hi⟩
  · exact hxy i (mt mem_sites.mp hi)

theorem Clean.mono (hg : Clean I W δ ω) (h : J ⊆ I) : Clean J W δ ω := by
  let extend (s : Config J) : Config I := fun i =>
    if hi : i.val ∈ J then s ⟨i.val,hi⟩ else false
  have hrestrict (s : Config J) : restrict h (extend s) = s := by
    funext i
    simp [extend,restrict,i.property]
  intro s r hne
  have hxy : Ising.Outside (σ := fun _ : ↥I => Bool) (sites I J) (extend s) (extend r) := by
    intro i hi
    simp only [extend, dite_eq_right (mt mem_sites.mpr hi)]
  have hgap := hg (extend s) (extend r) (fun he => hne (by
    rw [← hrestrict s, ← hrestrict r, he]))
  rwa [← energy_difference h hxy, hrestrict, hrestrict] at hgap

end Mbl.Heisenberg.Rotation

