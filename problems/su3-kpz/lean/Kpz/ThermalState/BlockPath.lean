import Kpz.ThermalState.BlockBound

/-!
# Positivity along the interval-weight deformation

An invertible Hermitian matrix cannot change signature along a
continuous path. On the set where it is positive, a local scalar
lower bound makes positivity open. The operator order makes the
same set closed.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable [Nonempty ι]

theorem positive_path {p : ℝ} (hp : 0 ≤ p) (F : ℝ → Matrix ι ι ℂ)
    (hc : Continuous F) (hh : ∀ t, (F t)ᴴ = F t)
    (hu : ∀ t ∈ Set.Icc (0:ℝ) p, IsUnit (F t)) (h0 : 0 ≤ F 0) :
    IsStrictlyPositive (F p) := by
  let Y := fun t : Set.Icc (0:ℝ) p => F t.val
  have hY : Continuous Y := hc.comp continuous_subtype_val
  let s := {t | 0 ≤ Y t}
  have hclosed : IsClosed s := isClosed_le continuous_const hY
  have hopen : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hy : IsStrictlyPositive (Y t) := ⟨ht, hu t.val t.property⟩
    obtain ⟨c,hc',he⟩ := (CFC.exists_pos_algebraMap_le_iff (Y t) (hh _)).2
      (fun _ hx => hy.spectrum_pos hx)
    rw [Algebra.algebraMap_eq_smul_one] at he
    have he' : ∀ᶠ u in 𝓝 t, ‖Y t - Y u‖ < c := by
      have h := ((tendsto_const_nhds (x := Y t)).sub (hY.tendsto t)).norm
      rw [sub_self, norm_zero] at h
      exact h.eventually (gt_mem_nhds hc')
    filter_upwards [he'] with u h
    have hh' : (Y t - Y u)ᴴ = Y t - Y u := by rw [conjTranspose_sub]; simp only [Y, hh]
    exact (le_add_iff_nonneg_right (Y t)).mp
      (sub_le_iff_le_add.mp ((upper_of_norm hh' h.le).trans he))
  have hs : IsClopen s := ⟨hclosed,hopen⟩
  let _ : PreconnectedSpace (Set.Icc (0:ℝ) p) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hne : s.Nonempty := ⟨⟨0,le_rfl,hp⟩, h0⟩
  have hu' : (⟨p,hp,le_rfl⟩ : Set.Icc (0:ℝ) p) ∈ s := by rw [hs.eq_univ hne]; trivial
  exact ⟨hu',hu p ⟨hp,le_rfl⟩⟩

end Kpz.ThermalState.Block
