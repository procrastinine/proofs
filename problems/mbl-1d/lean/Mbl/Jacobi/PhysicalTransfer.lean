module

public import Mbl.Jacobi.Observation

/-!
# Transferring physical tests between representations

An identification of the energy lists is sufficient to transfer both
tests. The unitary realizing it can depend on all the fields. In an
ambient system one can also freeze auxiliary couplings and retain only
the derivatives in a chosen set of coordinate directions.
-/

@[expose] public section
noncomputable section

open Function Matrix

namespace Mbl.Jacobi

open Probability

variable {I D J K Y : Type*} [DecidableEq I] [DecidableEq D]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {w r : ℝ} {x : I → ℝ} (A : SpectralBlock I J)

theorem pair_iff_physical (hw : 0 ≤ w) :
    PairTest A.levels w r x ↔ PhysicalTest A.hermitian w r x := by
  refine ⟨?_, physicalTest_of_pair A.spectrum hw⟩
  intro h
  by_contra hgood
  have hg : ¬PairTest (fun y => (A.hermitian y).eigenvalues) w r x :=
    fun hp => hgood (Or.inr hp)
  have hs : Injective (A.levels x) := by
    obtain ⟨σ,hσ⟩ := (A.spectrum x).permutation
    intro a b he
    apply σ.symm.injective
    apply injective_of_good hg hw
    rw [hσ, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, he]
  have hr := regular_labels A hs
  obtain ⟨σ,hσ,hn⟩ := local_order A.spectrum hr hs
  obtain ⟨a,b,hab,hh⟩ := h.resolve_left (not_not.mpr hr)
  obtain ⟨i,rfl⟩ := σ.surjective a
  obtain ⟨j,rfl⟩ := σ.surjective b
  refine hg (Or.inr ⟨i,j,ne_of_apply_ne _ hab,hh.imp ?_ ?_⟩)
  · intro he
    change |(A.hermitian x).eigenvalues i - (A.hermitian x).eigenvalues j| ≤ w
    rwa [hσ, Function.comp_apply, Function.comp_apply]
  · intro hf k
    have hd := ((hn i k).fun_sub (hn j k)).deriv_eq
    exact (congrArg abs hd).le.trans (hf k)

/-- The comparison needs the eigenvalues with multiplicity, but no
agreement of eigenvectors between the two descriptions. -/
theorem physical_transfer {H : (I → ℝ) → Matrix K K ℂ}
    (e : K ≃ J) (h : ∀ x, HasLevels (H x) (A.levels x ∘ e)) (hw : 0 ≤ w)
    (ht : PhysicalTest (fun y => (h y).hermitian) w r x) :
    PhysicalTest A.hermitian w r x := by
  apply (pair_iff_physical A hw).mp
  have hh := physicalTest_of_pair h hw ht
  refine hh.imp ?_ ?_
  · exact fun hd hr => hd (fun a i => hr (e a) i)
  · rintro ⟨a,b,hab,hp⟩
    exact ⟨e a,e b,e.injective.ne hab,hp⟩

/-- Keep only the coordinates selected by σ. All remaining dependence
may be included in the observation U, fixed by those coordinate changes. -/
theorem physical_freeze (G : SpectralBlock D J)
    (U : (D → ℝ) → Y) (σ : I ↪ D) (B : Y → SpectralBlock I J)
    (hfix : ∀ x i t, U (update x (σ i) t) = U x)
    (he : ∀ x, G.H x = (B (U x)).H (x ∘ σ)) (hw : 0 ≤ w)
    {z : D → ℝ} (ht : PhysicalTest G.hermitian w r z) :
    PhysicalTest (B (U z)).hermitian w r (z ∘ σ) := by
  apply (physical_iff_observation _ hw).mpr
  have hh := ((physical_iff_observation G hw).mp ht).mono_fields σ
  have hb : G.B ∘ σ = (B (U z)).B := by
    funext i
    have hu : update z (σ i) (z (σ i) + 1) ∘ σ =
        update (z ∘ σ) i (z (σ i) + 1) := by
      funext k
      by_cases h : k = i
      · subst k
        simp
      · rw [update_of_ne h, Function.comp_apply, update_of_ne (σ.injective.ne h)]
        rfl
    have h := he (update z (σ i) (z (σ i) + 1))
    rw [G.line,he z,hfix,hu,(B (U z)).line] at h
    simpa only [Function.comp_apply, add_sub_cancel_left, Complex.ofReal_one, one_smul,
      add_right_inj] using h
  rwa [he, hb] at hh

end Mbl.Jacobi
