import Kpz.ThermalCurrent.VertexQuadraticRenewal

/-!
# Inverse on the adjoint isotype in ordinary Hilbert–Schmidt norm

The domain is the full adjoint submodule of the register matrices.
The input of each block map is the actual positive Gibbs block
density, and the scalar phase records its physical length.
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

variable {p : ℕ} [NeZero p] {η : Bond p} {β u : ℝ}

variable [Nonempty α] {P} {L : Law} {z : ℂ}
    {W : P.Register p u} (H : W.Equilibrium η β L ρ)

def Register.series (W : P.Register p u) (η : Bond p) (β : ℝ) (L : Law)
    (z : ℂ) (X : Mat α) :=
  ∑' n : ℕ, (L.physicalWeight n : ℂ) • z^n • W.blockMap η β (n-1) X

theorem Register.series_sum (W : P.Register p u) (η : Bond p) (β : ℝ) (L : Law)
    (hz : ‖z‖ ≤ 1) (X : Mat α) :
    HasSum (fun n : ℕ => (L.physicalWeight n : ℂ) • z^n • W.blockMap η β (n-1) X)
      (W.series η β L z X) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (L.physical_mass.summable.mul_right ‖X‖)
  intro n
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (L.physical_nonneg _)]
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (n:=n) (norm_nonneg _) hz)).trans
      (W.block_bound _ _ _ _)) (L.physical_nonneg _)

namespace Register.Equilibrium

def read : P.Space ρ →ₗ[ℂ] Mat α :=
  P.isotype.subtype.comp (P.realize H.bounds).symm.toLinearMap

omit [Nonempty α] in
lemma read_mem (x : P.Space ρ) : H.read x ∈ P.isotype :=
  ((P.realize H.bounds).symm x).property

omit [Nonempty α] in
lemma read_inj : Function.Injective H.read :=
  P.isotype.subtype_injective.comp (P.realize H.bounds).symm.injective

omit [Nonempty α] in
lemma read_repr (x : P.isotype) : H.read (P.realize H.bounds x) = x.val := by
  change ((P.realize H.bounds).symm _).val = _
  rw [LinearEquiv.symm_apply_apply]

omit [Nonempty α] in
lemma read_norm (x : P.Space ρ) :
    hn (H.read x)^2 / 2 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ 2 * hn (H.read x)^2 := by
  have h := H.bounds.weighted_bound (H.read x)
  have he : ‖weighted ρ (H.read x)‖ = ‖x‖ := by
    change ‖(P.realize H.bounds ((P.realize H.bounds).symm x)).val‖ = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rwa [he] at h

omit [Nonempty α] in
lemma read_E (x : P.Space ρ) (j : ℕ) :
    H.read (H.E j x) = W.blockMap η β j (H.read x) :=
  H.read_repr (H.applyBlock j ((P.realize H.bounds).symm x))

variable (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h u) (hz : ‖z‖ ≤ 1)

include hN hv hr hz

theorem read_series (x : P.Space ρ) :
    H.read (∑' n : ℕ, (L.physicalWeight n:ℂ) • z^n • H.E (n-1) x) =
      W.series η β L z (H.read x) := by
  have he := (H.weighted_series hN hv hr hz x).hasSum.mapL H.read.toContinuousLinearMap
  refine HasSum.unique ?_ (W.series_sum η β L hz (H.read x))
  refine he.congr_fun fun n => ?_
  symm
  change H.read ((L.physicalWeight n:ℂ) • z^n • H.E (n-1) x) = _
  rw [map_smul,map_smul,H.read_E]

theorem weighted_estimate (x : P.Space ρ) :
    ‖x‖ ≤ Quadratic.cost V L * u^2 *
      ‖x - (∑' n : ℕ, (L.physicalWeight n:ℂ) • z^n • H.E (n-1) x)‖ := by
  let R := H.renewal hN hv hr
  have hd := cost_pos hv L
  have hw : 0 < u^2 := sq_pos_of_pos (by linarith [hr.large,width_pos s P.pos])
  have he : ∀ n, IsLinearMap ℂ (R.E n) := fun _ => H.linear _
  have h := (R.phase hw hd hz he).bound hw hd x
  rw [norm_smul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,← mul_assoc] at h
  exact h

include H in
theorem resolvent (hy : Y ∈ P.isotype) :
    (∃! X : Mat α, X ∈ P.isotype ∧ X - W.series η β L z X = Y) ∧
      ∀ X ∈ P.isotype, hn X ≤ 2 * Quadratic.cost V L * u^2 * hn (X - W.series η β L z X) := by
  let F (x : P.Space ρ) := x - ∑' n : ℕ, (L.physicalWeight n:ℂ) • z^n • H.E (n-1) x
  have hF (x : P.Space ρ) : H.read (F x) = H.read x - W.series η β L z (H.read x) := by
    unfold F
    rw [map_sub,H.read_series hN hv hr hz]
  constructor
  · let y := P.realize H.bounds ⟨Y,hy⟩
    obtain ⟨x,⟨hx,_⟩,hu⟩ := H.weighted_resolvent hN hv hr hz y
    refine ⟨H.read x,⟨H.read_mem x,?_⟩,?_⟩
    · rw [← hF,show F x = y from hx]
      exact H.read_repr _
    rintro Z ⟨hZ,hz'⟩
    let w := P.realize H.bounds ⟨Z,hZ⟩
    have hw : H.read w = Z := H.read_repr _
    have hw' : F w = y := H.read_inj (by rw [hF,hw,hz']; exact (H.read_repr ⟨Y,hy⟩).symm)
    have hh := H.weighted_estimate hN hv hr hz w
    change ‖w‖ ≤ _ * ‖F w‖ at hh
    rw [hw'] at hh
    exact hw.symm.trans (congrArg H.read (hu w ⟨hw',hh⟩))
  intro Z hZ
  let w := P.realize H.bounds ⟨Z,hZ⟩
  have hw : H.read w = Z := H.read_repr _
  rw [← hw,← hF]
  have hc := cost_pos hv L
  have hh := pow_le_pow_left₀ (norm_nonneg _) (H.weighted_estimate hN hv hr hz w) 2
  change ‖w‖^2 ≤ (_ * ‖F w‖)^2 at hh
  rw [mul_pow] at hh
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (hn_nonneg _))
  linarith [(H.read_norm w).1,mul_le_mul_of_nonneg_left (H.read_norm (F w)).2
    (sq_nonneg (Quadratic.cost V L * u^2))]

end Register.Equilibrium

variable [NeZero d]

abbrev series (P : Quadratic V α s h) (η : Bond d) (β : ℝ) (L : Law) (u : ℝ)
    (z : ℂ) (X : Mat α) := (P.base u).series η β L z X

theorem series_sum (P : Quadratic V α s h) (η : Bond d) (β : ℝ) (L : Law) (u : ℝ)
    (hz : ‖z‖ ≤ 1) (X : Mat α) :
    HasSum (fun n : ℕ => (L.physicalWeight n : ℂ) • z^n • P.blockMap η β u (n-1) X)
      (P.series η β L u z X) := by
  exact (P.base u).series_sum η β L hz X

end Quadratic
end Kpz.ThermalCurrent
