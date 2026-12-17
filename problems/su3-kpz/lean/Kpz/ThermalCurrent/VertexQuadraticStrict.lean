import Kpz.ThermalCurrent.VertexQuadraticRigid

/-!
# Strict one-step contraction on the quotient by constants

The singleton channel preserves normalized trace. Its compression is
strictly contractive on the traceless subspace because rigidity rules
out equality in the orthogonal projection. Compactness is used only
at fixed auxiliary dimension.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.Profile.Scatter.Gap
variable [Nonempty α]

lemma strict_hn (hv : 0 < V.cT) (hu : 32*width s h ≤ u) (ht : ntr X = 0)
    (hx : X ≠ 0) : hn (singleton (P.gate u) X) < hn X := by
  let R := P.gate u
  have hd : hn (P.residual u X)^2 > 0 := by
    refine sq_pos_of_ne_zero ?_
    intro hz
    have h₁ := hn_eq_zero hz
    rw [P.residual_channel,sub_eq_zero] at h₁
    obtain ⟨z,hz'⟩ := P.rigid hv hu h₁
    rw [hz',ntr_smul,ntr_one,mul_one] at ht
    exact hx (by rw [hz',ht,zero_smul])
  have hm := singleton_square R X
  change (d:ℝ) * hn X^2 = (d:ℝ) * hn (singleton R X)^2 + hn (P.residual u X)^2 at hm
  have hq : hn (singleton R X)^2 < hn X^2 :=
    lt_of_mul_lt_mul_left (by linarith : (d:ℝ)*hn (singleton R X)^2 < (d:ℝ)*hn X^2)
      (Nat.cast_nonneg _)
  exact lt_of_pow_lt_pow_left₀ 2 (hn_nonneg _) hq

omit [DecidableEq α] [Nonempty α] in
private lemma continuous_hn : Continuous (fun X : Mat α => hn X) :=
  hsEquiv.toLinearMap.continuous_of_finiteDimensional.norm

theorem strict (hv : 0 < V.cT) (hu : 32*width s h ≤ u) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ X : Mat α, ntr X = 0 →
      hn (singleton (P.gate u) X) ≤ θ * hn X := by
  let s₀ : Set (Mat α) := {X | hn X = 1 ∧ ntr X = 0}
  have hc : IsCompact s₀ := by
    refine (isCompact_closedBall (0:Mat α) 1).of_isClosed_subset ?_ ?_
    · have hntr : Continuous (fun X : Mat α => ntr X) :=
        continuous_const.mul continuous_id.matrix_trace
      rw [show s₀ = {X : Mat α | hn X = 1} ∩ {X | ntr X = 0} from rfl]
      exact (isClosed_eq continuous_hn continuous_const).inter (isClosed_eq hntr continuous_const)
    · intro X hX
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (Kpz.Profile.Scatter.operator_le_hn _).trans_eq hX.1
  have hg : Continuous (fun X => hn (singleton (P.gate u) X)) :=
    continuous_hn.comp (singleton _).continuous_of_finiteDimensional
  have hθ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ X ∈ s₀, hn (singleton (P.gate u) X) ≤ θ := by
    by_cases hs : s₀.Nonempty
    · obtain ⟨Z,hZ,hmax⟩ := hc.exists_isMaxOn hs hg.continuousOn
      have hn : Z ≠ 0 := by
        intro h
        have hh := hZ.1
        simp [h,hn] at hh
      exact ⟨_,hn_nonneg _,(P.strict_hn hv hu hZ.2 hn).trans_eq hZ.1,fun _ hx => hmax hx⟩
    · exact ⟨0,le_rfl,zero_lt_one,fun X hx => False.elim (hs ⟨X,hx⟩)⟩
  obtain ⟨θ,hp,hq,hk⟩ := hθ
  refine ⟨θ,hp,hq,fun X hX => ?_⟩
  by_cases hx : X = 0
  · simp [hx,hn]
  have hn' : 0 < hn X := (hn_nonneg _).lt_of_ne (fun h => hx (hn_eq_zero h.symm))
  let z : ℂ := ((hn X:ℝ):ℂ)⁻¹
  have hz : ‖z‖ = (hn X)⁻¹ := by
    rw [show z = _ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn']
  have he : z • X ∈ s₀ := ⟨by rw [hn_smul,hz,inv_mul_cancel₀ hn'.ne'],
    by rw [ntr_smul,hX,mul_zero]⟩
  have ht := hk _ he
  rw [map_smul,hn_smul,hz,inv_mul_le_iff₀ hn',mul_comm] at ht
  exact ht

end Quadratic
end Kpz.ThermalCurrent
