module

public import Mbl.Localization.LabelWindow
public import Mbl.Localization.Boundary
public import Mbl.Localization.JointSupport

/-!
# Localizing a conserved spin in both physical degrees of freedom

At each radius, first fix the distant conserved labels and then truncate
the selected mobile mode. The first approximation is controlled by a
deleted-spectrum test. The second uses the tails of the mode. The final
operator is a traceless Hermitian involution supported in the physical
tensor product of mobile spins and conserved labels.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator

namespace Sector

variable {I α : Type*} [DecidableEq I] [Fintype I] [DecidableEq α] [Fintype α] [Nonempty α]
    {p : I → ℤ} {F : (I → α) → Matrix I I ℝ} {i : I} {x : I → ℝ}
    {R : ℕ} {d q g : ℝ}

/-- For each n, exclude a near coincidence with the deleted spectrum
in the interval of radius 2n, simultaneously for all labels. -/
def Separated (p : I → ℤ) (F : (I → α) → Matrix I I ℝ) (x : I → ℝ) (i : I) (q : ℝ) : Prop :=
  ∀ n τ, ¬ NearMinor (F τ) (window (distance p i) (2 * n)) i (2 * q ^ (n + 1)) x

/-- Total approximation error for the joint spin and label truncation. -/
def jointError (d q : ℝ) (n : ℕ) : ℝ := Spin.boundaryError q n + Spin.tailError d n

/-- Physical locality with all dependence on the conserved labels
confined to the approximating interval. -/
def JointSign (p : I → ℤ) (R : ℕ) (i : I) (Q : Operator I (I → α)) (d q : ℝ) : Prop :=
  ∀ n : ℕ, ∃ Y : Operator I (I → α), JointOn (window (distance p i) (2 * n + R)) Y ∧
    Y.IsHermitian ∧ Y * Y = 1 ∧ trace Y = 0 ∧ ‖Q - Y‖ ≤ jointError d q n

/-- The same conserved sign works at every radius and all times.
The interaction range enlarges the interval by exactly R sites on each side. -/
theorem joint_sign (hp : Function.Injective p) (hf : LocalBackground p F R)
    (hA : ∀ τ, (F τ).IsHermitian) (hg : ∀ τ, Hopping (F τ) g) (hg' : g ≤ 1)
    (hd : 0 ≤ d) (hq : 0 < q) (hq' : q ≤ 1 / 64) (hdq : d ≤ q ^ 2)
    (hl : ∀ τ, LocalizedAt p i (modeBasis (hA τ) x) d) (hn : Separated p F x i q) :
    JointSign p R i (integral hp hA x i) d q := by
  intro n
  let S := window (distance p i) (2 * n)
  let T := window (distance p i) (2 * n + R)
  have hst : S ⊆ T := fun k hk => mem_window.mpr
    ((mem_window.mp hk).trans (Nat.le_add_right _ _))
  have hd' : d < 1 / 17 := by linarith [small_decay hq hq' hdq]
  choose Y hy hw hsq htr ht using
    fun τ => Spin.quasiLocal_of_localized hp (hl τ) hd hd' n
  let B := fun τ => Y (trim T τ)
  have hs : ∀ τ, OnSites T (B τ : Op (fun _ : I => Bool)) :=
    fun τ => (hy (trim T τ)).mono hst
  have hf' : ∀ τ υ, (∀ k ∈ T, τ k = υ k) → B τ = B υ :=
    fun _ _ he => congrArg Y (trim_congr he)
  refine ⟨blockDiagonal B, joint_support hs hf', Blocks.hermitian fun τ => hw (trim T τ),
    Blocks.square fun τ => hsq (trim T τ), ?_, ?_⟩
  · simp only [Matrix.trace_blockDiagonal, B, htr, Finset.sum_const_zero]
  · have he (τ : I → α) :
        ‖Spin.observable hp (hA τ) x i - B τ‖ ≤ jointError d q n := by
      let υ := trim T τ
      have hb := Spin.boundary_stability hp (hl τ) (hl υ) (hA τ) (hg τ) (hg υ) hg'
        hd hq hq' hdq n (trim_same hf i n τ) (hn n τ)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (Spin.observable hp (hA υ) x i) _).trans
        (add_le_add hb (ht υ))
    rw [integral, ← Matrix.blockDiagonal_sub]
    exact Blocks.norm_le ((norm_nonneg _).trans (he (Classical.arbitrary _))) he

end Sector

end Mbl.Localization
