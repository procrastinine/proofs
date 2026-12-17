import Kpz.Yangian.SupportedRay
import Kpz.ThermalCurrent.PowerTransport

/-!
# Transport from the support of a highest weight

The root system and highest weight are constructed from the spin
matrices. All powers of a node of mark one lead directly to the
transport law. The other possibility is a single fundamental weight
at a short node of higher mark. This reduction retains the original matrix
observable in every probe direction.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}

open Kpz.Setting Kpz.ThermalRegister.Casimir

/-- A fundamental highest weight at a short node that occurs at least
twice in the longest root of a normalized frame. -/
def HighMarkFundamental (V : Rep G (Fin d)) : Prop :=
  ∃ (r : ℕ) (J K : Type) (_ : Fintype J) (_ : Fintype K) (_ : DecidableEq K)
    (R : RootBasis V (Fin r) J) (ρ : Fin r → ℝ) (D : SimpleRoots R K)
    (x : Matrix (Fin d) Unit ℂ) (i : K) (H : D.HighestWeight (Pi.single i 1) (x*xᴴ)),
    RootFrame R ρ ∧ FullRank R.rootWeight ∧ R.HighestColumn H.ν x ∧ R.Commuting ∧
    R.rootWeight (D.α i) ⬝ᵥ R.rootWeight (D.α i) < 2 ∧ 2 ≤ D.m i D.θ ∧ (∀ a j, D.m a j ≤ D.m a D.θ) ∧
    (∀ j k, ∃ z : ℤ, 2 * (R.rootWeight j ⬝ᵥ R.rootWeight k) =
      z * (R.rootWeight j ⬝ᵥ R.rootWeight j))

variable {y : Fin N → ℝ} {σ : ℝ} {k : Two d}

theorem CommutingRoots.normalized_support [NeZero d] [NeZero N] (h : CommutingRoots V)
    (hV : 0 < V.cT) :
    ∃ (t : ℝ) (hp : 0 < t),
      (∃ (r : ℕ) (J : Type) (_ : Fintype J)
        (R : RootBasis (Rescale.representation V hp.ne') (Fin r) J)
        (ω ρ : Fin r → ℝ) (p : ℕ), PowerRay R ω ρ p) ∨
      HighMarkFundamental (Rescale.representation V hp.ne') := by
  classical
  obtain ⟨t,hp,r,J,K,τ,κ,R,ρ,D,x,f,H,fr,full,hx,_,hc,hm,hz⟩ :=
    normalized_cartan hV h
  refine ⟨t,hp,?_⟩
  rcases H.ray_or_high_mark fr full hx hm hc with ⟨ω,p,h⟩ | ⟨i,hi,hf⟩
  · exact Or.inl ⟨r,J,τ,R,ω,ρ,p,h⟩
  · subst f
    have hs : R.rootWeight (D.α i) ⬝ᵥ R.rootWeight (D.α i) < 2 := by
      refine lt_of_le_of_ne (fr.short _) fun he => ?_
      have hm' := H.long_mark fr hc (i:=i) (by simp) he (hz _)
      omega
    exact Or.inr ⟨r,J,K,τ,κ,inferInstance,R,ρ,D,x,i,H,fr,full,hx,hc,hs,hi,hm,hz⟩

theorem normalized_support (hd : 2 ≤ d) (hh : kᴴ = k) (hi : Invariant V k)
    (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V k σ (V.act y)) :
    ∃ (t : ℝ) (hp : 0 < t),
      (∃ (r : ℕ) (J : Type) (_ : Fintype J)
        (R : RootBasis (Rescale.representation V hp.ne') (Fin r) J)
        (ω ρ : Fin r → ℝ) (p : ℕ), PowerRay R ω ρ p) ∨
      HighMarkFundamental (Rescale.representation V hp.ne') := by
  let S := ht.setting hd hh hi hy hσ
  have : NeZero N := ⟨S.N_pos.ne'⟩
  have : NeZero d := ⟨by omega⟩
  exact CommutingRoots.normalized_support (commuting_of_test ht hi hh S.cV_pos.ne' hy hσ) S.cV_pos

variable [NeZero d] {η : Bond d}

theorem rescaled_rows {t : ℝ} {hp : 0 < t} [Nonempty J]
    {U : RootBasis (Rescale.representation V hp.ne') I J}
    (fr : RootFrame U ρ) (rows : GradedSite (Rescale.representation V hp.ne'))
    (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y))
    (v : Fin N → ℝ) (hv : v ≠ 0) (β : ℝ) : ThreeHalves η (V.act v) β ↔ σ ≠ 0 := by
  have ht' := Rescale.test hp.ne' ht
  rw [← Rescale.observable hp.ne' V y] at ht'
  have ht₀ := rows.transport_iff fr he (Rescale.invariant hp.ne' hi)
    (smul_ne_zero (inv_ne_zero hp.ne') hy) ht' (smul_ne_zero (inv_ne_zero hp.ne') hv) β
  rw [Rescale.observable] at ht₀
  exact ht₀.trans ⟨right_ne_zero_of_mul,mul_ne_zero (pow_ne_zero _ hp.ne')⟩

theorem transport_or_high_mark (hd : 2 ≤ d) (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) :
    (∀ (v : Fin N → ℝ), v ≠ 0 → ∀ β : ℝ, ThreeHalves η (V.act v) β ↔ σ ≠ 0) ∨
    (σ ≠ 0 ∧ ∃ (t : ℝ) (hp : 0 < t), HighMarkFundamental (Rescale.representation V hp.ne')) := by
  by_cases hσ : σ = 0
  · subst σ
    exact Or.inl fun v _ β => iff_of_false (zero_test_no_transport he hi hy ht _ β).2.2.2
      (not_not_intro rfl)
  have hh : kᴴ = k := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg kᴴ = toCfg k
    rw [← toCfg_conjTranspose,← he,η.herm]
  obtain ⟨t,hp,h⟩ := normalized_support hd hh hi hy hσ ht
  rcases h with ⟨r,J,τ,R,ω,ρ,p,h⟩ | h
  · have : Nonempty J := ⟨h.long.choose⟩
    exact Or.inl (rescaled_rows (hp:=hp) h.frame h.rows he hi hy ht)
  · exact Or.inr ⟨hσ,t,hp,h⟩

/-- For a simply laced frame the root lengths supply all
representation-theoretic data needed by the transport theorem. -/
theorem equal_length_rows (D : SimpleRoots R K)
    (fr : RootFrame R ρ) (full : FullRank R.rootWeight)
    (he : ∀ j, R.rootWeight j ⬝ᵥ R.rootWeight j = 2) : GradedSite V := by
  intro hd k hh hi y σ hy hσ ht
  have : Nonempty J := ⟨D.θ⟩
  obtain ⟨ω,p,hp⟩ := D.equal_length_ray fr full he
    (R.commuting_root_operators hi hh fr.positive.ne' hy hσ ht)
  exact hp.rows hd k hh hi y σ hy hσ ht

theorem equal_length_transport (D : SimpleRoots R K)
    (fr : RootFrame R ρ) (full : FullRank R.rootWeight)
    (hl : ∀ j, R.rootWeight j ⬝ᵥ R.rootWeight j = 2)
    (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) {w : Fin N → ℝ} (hw : w ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act w) β ↔ σ ≠ 0 := by
  have : Nonempty J := ⟨D.θ⟩
  exact (equal_length_rows D fr full hl).transport_iff fr he hi hy ht hw β

end Kpz.Yangian.RootConstruction
