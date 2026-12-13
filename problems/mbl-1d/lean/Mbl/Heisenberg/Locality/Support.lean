module

public import Mbl.Heisenberg.Model
public import Mbl.LateTime.Disjoint
public import Mbl.Memory.Barrier
public import Mbl.Memory.Exact

/-!
# Supports of observables on the integer chain

Supports are specified in the original integer coordinates, so an estimate
on a local observable can be used in any volume containing those sites.
The product system definition gives both disjoint commutation and exact
factorization of the normalized trace.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

variable {Λ S T : Finset ℤ} {A B : Op Λ} {i : ℤ}

/-- A matrix supported on the sites of the volume that lie in `S`. -/
def Supported (S : Finset ℤ) {Λ : Finset ℤ} (A : Op Λ) : Prop :=
  ProductSystem.OnSites (σ := fun _ : ↥Λ => Bool) (univ.filter fun i : ↥Λ => i.val ∈ S) A

namespace Supported

theorem mono (ha : Supported S A) (h : S ⊆ T) : Supported T A :=
  ProductSystem.OnSites.mono ha fun _ hi =>
    mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hi).2⟩

theorem volume (A : Op Λ) : Supported Λ A := by
  constructor
  · intro x y _ i hi
    exact False.elim (hi (mem_filter.mpr ⟨mem_univ _, i.property⟩))
  · intro g hg x y
    have he (z : Config Λ) : ProductSystem.relabel g z = z := by
      funext i
      exact hg i (mem_filter.mpr ⟨mem_univ _, i.property⟩) _
    rw [he x, he y]

theorem add (ha : Supported S A) (hb : Supported S B) : Supported S (A+B) :=
  ProductSystem.OnSites.add ha hb

theorem sub (ha : Supported S A) (hb : Supported S B) : Supported S (A-B) :=
  ProductSystem.OnSites.sub ha hb

theorem mul (ha : Supported S A) (hb : Supported S B) : Supported S (A*B) :=
  ProductSystem.OnSites.mul ha hb

theorem star (ha : Supported S A) : Supported S (Star.star A) :=
  ProductSystem.OnSites.adjoint ha

theorem smul (ha : Supported S A) (c : ℂ) : Supported S (c • A) :=
  ProductSystem.OnSites.smul ha c

theorem zero (S : Finset ℤ) : Supported S (0 : Op Λ) := ProductSystem.onSites_zero _

theorem one (S : Finset ℤ) : Supported S (1 : Op Λ) := by
  have h : (1 : Op Λ) = realDiag (fun _ => 1) := by simp [realDiag]
  rw [h]
  exact ProductSystem.onSites_diagonal (fun _ _ _ => rfl)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Op Λ} (h : ∀ k ∈ s, Supported S (F k)) :
    Supported S (∑ k ∈ s, F k) := ProductSystem.onSites_sum s h

private theorem disjoint_sites (h : Disjoint S T) :
    Disjoint (univ.filter fun i : ↥Λ => i.val ∈ S) (univ.filter fun i : ↥Λ => i.val ∈ T) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    Finset.disjoint_left.mp h (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem commute (ha : Supported S A) (hb : Supported T B) (h : Disjoint S T) :
    Commute A B := ProductSystem.OnSites.commute ha hb (disjoint_sites h)

theorem trace_mul (ha : Supported S A) (hb : Supported T B) (h : Disjoint S T)
    (hA : A.IsHermitian) :
    normalizedTrace (A * B) = normalizedTrace A * normalizedTrace B :=
  normalizedTrace_disjoint ha hb (disjoint_sites h) hA

end Supported

theorem Z_supported (Λ : Finset ℤ) (i : ℤ) : Supported {i} (Z Λ i) := by
  unfold Z
  split
  · rename_i hi
    refine ProductSystem.onSites_diagonal (D := Ising.spin (⟨i,hi⟩ : ↥Λ)) ?_
    intro x y h
    have he := h (⟨i,hi⟩ : ↥Λ) (by simp)
    simp only [Ising.spin, he]
  · exact Supported.zero _

theorem swapOp_supported (i j : ↥Λ) : Supported {i.val, j.val} (swapOp i j) := by
  constructor
  · intro x y h k hk
    have he : swapSites i j x = y := by
      by_contra hn
      exact h (by simp [swapOp, hn])
    have hki : k ≠ i := fun he => hk (by simp [he])
    have hkj : k ≠ j := fun he => hk (by simp [he])
    rw [← he]
    change x k = x (Equiv.swap i j k)
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  · intro g hg x y
    have hf : swapSites i j (ProductSystem.relabel g x) =
        ProductSystem.relabel g (swapSites i j x) := by
      funext k
      change g (Equiv.swap i j k) (x (Equiv.swap i j k)) = g k (x (Equiv.swap i j k))
      by_cases hi : k = i
      · subst k
        rw [Equiv.swap_apply_left, hg i (by simp), hg j (by simp)]
      by_cases hj : k = j
      · subst k
        rw [Equiv.swap_apply_right, hg i (by simp), hg j (by simp)]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    have he : ProductSystem.relabel g (swapSites i j x) = ProductSystem.relabel g y ↔
        swapSites i j x = y := (Equiv.piCongrRight g).injective.eq_iff
    simp [swapOp, hf, he]

theorem exchange_supported (Λ : Finset ℤ) (i : ℤ) :
    Supported {i, i + 1} (exchange Λ i) := by
  unfold exchange
  split
  · rename_i h
    exact ((swapOp_supported (⟨i,h.1⟩ : ↥Λ) ⟨i+1,h.2⟩).smul _).sub ((Supported.one _).smul _)
  · exact Supported.zero _

@[simp] theorem normalizedTrace_Z (Λ : Finset ℤ) (i : ℤ) : normalizedTrace (Z Λ i) = 0 := by
  unfold normalizedTrace Z
  split <;> simp [Ising.siteZ_trace]

theorem normalizedTrace_Z_mul (h : Supported S A) (hi : i ∉ S) :
    normalizedTrace (Z Λ i * A) = 0 := by
  rw [(Z_supported Λ i).trace_mul h (by simpa using hi)
    (Z_selfAdjoint Λ i).isHermitian, normalizedTrace_Z, zero_mul]

end Mbl.Heisenberg
