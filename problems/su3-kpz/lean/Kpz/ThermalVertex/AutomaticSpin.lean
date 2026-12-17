import Kpz.ThermalVertex.HighestSpin
import Kpz.Yangian.TorusDatum
import Kpz.Yangian.RationalSquare

/-!
# Uniqueness of the spin copy from the local Yangian equation

The construction of a Cartan subalgebra and a highest vector removes
the need to supply root data. This also applies when the representation
on a separate auxiliary space is reducible.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open Kpz.Yangian.RootConstruction

namespace Kpz

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {σ : ℝ} {y : Fin N → ℝ}

namespace ThermalVertex

theorem SingleSpin.of_rescale {t : ℝ} {ht : t ≠ 0}
    (hs : SingleSpin (Rescale.representation V ht)) : SingleSpin V := by
  intro T hT
  have hu : ThermalCurrent.Covariant (Rescale.representation V ht) T := by
    intro b
    apply LinearMap.ext
    intro X
    simp only [LinearMap.comp_apply, Rescale.spin, ad_smul_left, map_smul]
    exact congrArg (fun Y : One d => (t:ℂ) • Y) (LinearMap.congr_fun (hT b) X)
  obtain ⟨z,hz⟩ := hs T hu
  exact ⟨z, fun v => by simpa only [Rescale.observable] using hz (t⁻¹ • v)⟩

theorem singleSpin_of_local [NeZero d] (ht : Test V h σ (V.act y))
    (hi : Invariant V h) (hh : hᴴ = h) (hy : y ≠ 0) (hσ : σ ≠ 0) :
    SingleSpin V := by
  have : NeZero N := ⟨by
    rintro rfl
    exact hy (Subsingleton.elim _ _)⟩
  by_cases hp : 0 < V.cT
  · obtain ⟨t,ht',r,J,K,_,_,R,ρ,D,fr,_⟩ := simple_roots V hp
    have : Nonempty J := ⟨D.θ⟩
    obtain ⟨ν,x,hx⟩ := fr.highest
    have hr := Rescale.test ht'.ne' ht
    rw [← Rescale.observable ht'.ne' V y] at hr
    exact SingleSpin.of_rescale (singleSpin_of_test hr (Rescale.invariant ht'.ne' hi)
      hh fr.positive (smul_ne_zero (inv_ne_zero ht'.ne') hy)
      (mul_ne_zero (pow_ne_zero 2 ht'.ne') hσ) hx fr.faithful fr.chamber)
  · have he (i : Fin N) : V.T i = 0 := by
      by_contra hn
      have hu := re_ntr_conjTranspose_mul_self_pos _ hn
      rw [V.herm, V.trace_orth, ite_eq_left rfl, Complex.ofReal_re] at hu
      exact hp hu
    intro T _
    exact ⟨0, fun _ => by simp [Rep.act, he]⟩

end ThermalVertex

theorem Yangian.RationalSquare.singleSpin [NeZero d] (Q : RationalSquare V) :
    ThermalVertex.SingleSpin V := by
  cases isEmpty_or_nonempty (Fin N) with
  | inl hN =>
    intro T _
    exact ⟨0, fun _ => by simp [Rep.act]⟩
  | inr hN =>
    exact ThermalVertex.singleSpin_of_local (Q.test 1) Q.invariant Q.herm one_ne_zero
      (by norm_num)

end Kpz
