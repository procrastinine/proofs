import Kpz.ThermalRegister.CutBoxCompare
import Kpz.ThermalCorrected.WeightTrace
import Kpz.ThermalDefect.CutChargeMean
import Kpz.ThermalDefect.Last
import Kpz.ThermalDefect.RealPair

/-!
# The thermal state at a cut compared with the normalized trace

A register that couples weakly to each site almost loses the memory of the Gibbs state around it.
Suppose that conjugation by one gate changes an observable `D` of the register by at most `κ`, and
that the end terms of the row are bounded by `B`. In a box with `n` sites on the left of the cut,
the row moves the cut to the left end of the box, where only the end term couples the register to
the sites. The expectation of `D` is therefore the normalized trace, up to `n κ` and a multiple of
`B`. The dependence on the box decreases exponentially with `n`, uniformly in the dimension of the
register, so that the same comparison is true in the limit of large boxes.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} {α : Type} [Fintype α] [DecidableEq α] {R : Gate α d} {κ B : ℝ}

/-- The change of a register observable under conjugation by one gate. -/
def drift (R : Gate α d) (D : Matrix α α ℂ) : ℝ :=
  ‖R.Rᴴ * auxHom α (Fin d) D * R.R - auxHom α (Fin d) D‖

lemma conj_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1)
    (A : Matrix ι ι ℂ) : ‖Uᴴ * A * U‖ ≤ ‖A‖ := by
  have h₁ : ‖U‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hu] at h
    have h₂ : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
      rcases isEmpty_or_nonempty ι with hi | hi
      · rw [Subsingleton.elim (1 : Matrix ι ι ℂ) 0,norm_zero]; exact zero_le_one
      · exact norm_one.le
    nlinarith [norm_nonneg U]
  have h₃ : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc ‖Uᴴ * A * U‖ ≤ ‖Uᴴ‖ * ‖A‖ * ‖U‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

/-- Conjugation by `k` gates changes the observable by at most `k` times its change under one. -/
lemma drift_iterate [NeZero d] [Nonempty α] (D : Matrix α α ℂ) {r : ℕ} (k : ℕ) (hk : k ≤ r) :
    ‖(R.Uk (r := r) k)ᴴ * auxHom α (Cfg d r) D * R.Uk k - auxHom α (Cfg d r) D‖ ≤
      k * drift R D := by
  induction k with
  | zero => simp [Gate.Uk]
  | succ k ih =>
    have h₁ := ih (by omega)
    rw [R.Uk_succ (show k < r by omega)]
    have h₂ : (R.Rg (r := r) ⟨k,by omega⟩)ᴴ * auxHom α (Cfg d r) D * R.Rg ⟨k,by omega⟩ -
        auxHom α (Cfg d r) D =
        thA ⟨k,by omega⟩ (R.Rᴴ * auxHom α (Fin d) D * R.R - auxHom α (Fin d) D) := by
      rw [map_sub,map_mul,map_mul,thA_aux,Gate.Rg,thA_conjTranspose]
    have h₃ : (R.Rg (r := r) ⟨k,by omega⟩ * R.Uk k)ᴴ * auxHom α (Cfg d r) D *
          (R.Rg ⟨k,by omega⟩ * R.Uk k) - auxHom α (Cfg d r) D =
        (R.Uk k)ᴴ * ((R.Rg (r := r) ⟨k,by omega⟩)ᴴ * auxHom α (Cfg d r) D * R.Rg ⟨k,by omega⟩ -
          auxHom α (Cfg d r) D) * R.Uk k +
        ((R.Uk (r := r) k)ᴴ * auxHom α (Cfg d r) D * R.Uk k - auxHom α (Cfg d r) D) := by
      rw [conjTranspose_mul]
      noncomm_ring
    rw [h₃,h₂]
    refine (norm_add_le _ _).trans ?_
    have h₄ := (conj_norm (R.Uk_unitary (r := r) k).1 (thA ⟨k,by omega⟩
      (R.Rᴴ * auxHom α (Fin d) D * R.R - auxHom α (Fin d) D))).trans (ThermalDefect.term_norm _ _)
    push_cast
    unfold drift at h₁ ⊢
    linarith

namespace Train

variable [NeZero d] [Nonempty α] {η : Bond d}

omit [NeZero d] [Nonempty α] in
lemma register_norm (D : Matrix α α ℂ) (n : ℕ) : ‖register d D n‖ ≤ ‖D‖ := by
  let f : Matrix α α ℂ →⋆ₐ[ℂ] Joint α d (edges n+1) :=
    { auxHom α _ with map_star' := fun X => (conjTranspose_auxHom X).symm }
  exact NonUnitalStarAlgHom.norm_apply_le f D

omit [Nonempty α] in
lemma free_register (β : ℝ) (D : Matrix α α ℂ) (n : ℕ) :
    gibbs (free η α (edges n)) β (register d D n) = ntr D := by
  have he : ptrA (auxHom α (Cfg d (edges n+1)) D) = ntr D • 1 := by
    ext a b
    simp only [ptrA,auxHom_apply,kronecker_apply,Matrix.smul_apply,ntr,
      Matrix.trace,Matrix.diag_apply,smul_eq_mul]
    rw [← Finset.sum_mul,mul_assoc]
  rw [free,gibbs_joint,register,he,gibbs_smul,gibbs_one _ _ (η.HZ_conjTranspose _ _),mul_one]

/-- In a finite box the state at the cut is close to the normalized trace. -/
theorem register_box (T : Train η R) (β : ℝ) (D : Matrix α α ℂ) (n : ℕ) :
    ‖gibbs (T.centre n) β (register d D n) - ntr D‖ ≤
      (n+2) * drift R D + 2*|β| * T.B * ‖D‖ := by
  have h₁ : ‖fullRegister R D n - register d D n‖ ≤ ((n+2 : ℕ):ℝ) * drift R D :=
    drift_iterate D (n+2) (by unfold edges; omega)
  have h₂ : ‖gibbs (T.energy false n) β (register d D n) -
      gibbs (free η α (edges n)) β (register d D n)‖ ≤ 2*|β| * T.B * ‖D‖ := by
    refine (WeightVariation.gibbs_lipschitz (T.energy_herm _ _) (free_herm _) β _).trans ?_
    have h₃ : ‖T.energy false n - free η α (edges n)‖ ≤ T.B := by
      rw [energy,add_sub_cancel_left]
      exact (T.local_term _ _).bound
    have h₄ := (T.local_term 0 false).nonneg
    have h₅ := register_norm (d := d) D n
    gcongr
  rw [free_register] at h₂
  rw [register_value]
  have h₃ := (norm_gibbs_le (T.energy false n) (fullRegister R D n - register d D n) β
    (T.energy_herm _ _)).trans h₁
  rw [gibbs_sub] at h₃
  push_cast at h₃
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
        (gibbs (T.energy false n) β (register d D n)) _
    _ ≤ _ := add_le_add h₃ h₂

end Train

open Train in
/-- **The register at a cut.** For end terms bounded by one, the expectation of a register
observable at the cut differs from its normalized trace by an exponentially small multiple of its
norm, its change under a number of gates proportional to the exponent, and a multiple of the end
terms. The constants depend on the bond and the inverse temperature only. -/
theorem register_state [NeZero d] (η : Bond d) (β : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d} (T : Train η R),
        T.FixedEnds → T.B ≤ 1 → ∀ (D : Matrix α α ℂ) {l n : ℕ}, 1 ≤ l → K*l ≤ n →
        ‖gibbs (T.centre n) β (register d D n) - ntr D‖ ≤
          C*((1/2)^l + T.B)*‖D‖ + (K*l+2)*drift R D := by
  obtain ⟨K,hK,C,hC,h⟩ := box_comparison η β 1 (le_refl 2)
  refine ⟨K,hK,C + 2*|β|,by positivity,?_⟩
  intro α _ _ _ R T hT hB D l n hl hn
  have h₁ : Middle (d:=d) (K*l) 0 (1 : Joint α d (edges (K*l)+1)) := by
    intro _ _ _ _ _
    rw [Matrix.mul_one,Matrix.one_mul]
  have h₂ := h T hT hB hl (Nat.zero_le l) le_rfl hn 1 (register d D (K*l)) h₁
    (Middle.aux (K*l) 0 D)
  have h₃ : boxPad (α:=α) (d:=d) (K*l) n (register d D (K*l)) = register d D n := pad_aux D
  rw [show boxPad (α:=α) (d:=d) (K*l) n 1 = 1 from pad_one,h₃,conjTranspose_one,Matrix.one_mul,
    conjTranspose_one,Matrix.one_mul,rms_unit,mul_one] at h₂
  have h₄ : T.rms β (K*l) (register d D (K*l)) ≤ ‖D‖ := (rms_le ..).trans (register_norm D _)
  have h₅ := T.register_box β D (K*l)
  have hB₀ := (T.local_term 0 false).nonneg
  have h₆ : C * (1/2)^l * T.rms β (K*l) (register d D (K*l)) ≤ C * (1/2)^l * ‖D‖ := by gcongr
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
        (gibbs (T.centre (K*l)) β (register d D (K*l))) _
    _ ≤ C * (1/2)^l * ‖D‖ + (((K*l : ℕ):ℝ)+2) * drift R D + 2*|β| * T.B * ‖D‖ := by
        linarith
    _ ≤ _ := by
        have h₇ : 0 ≤ 2*|β| * (1/2:ℝ)^l * ‖D‖ := by positivity
        have h₈ : 0 ≤ C * T.B * ‖D‖ := by positivity
        push_cast
        nlinarith

lemma drift_nonneg (R : Gate α d) (D : Matrix α α ℂ) : 0 ≤ drift R D := norm_nonneg _

lemma drift_square [NeZero d] [Nonempty α] (R : Gate α d) (E : Matrix α α ℂ) :
    drift R (E*E) ≤ 2 * ‖E‖ * drift R E := by
  have ha : ‖auxHom α (Fin d) E‖ ≤ ‖E‖ := by
    let f : Matrix α α ℂ →⋆ₐ[ℂ] Matrix (α × Fin d) (α × Fin d) ℂ :=
      { auxHom α _ with map_star' := fun X => (conjTranspose_auxHom X).symm }
    exact NonUnitalStarAlgHom.norm_apply_le f E
  let X := auxHom α (Fin d) E
  let Y := R.Rᴴ * X * R.R
  have hy : ‖Y‖ ≤ ‖E‖ := (conj_norm R.unit_left X).trans ha
  have he : R.Rᴴ * auxHom α (Fin d) (E*E) * R.R - auxHom α (Fin d) (E*E) =
      Y * (Y - X) + (Y - X) * X := by
    have h₁ : Y * Y = R.Rᴴ * (X * X) * R.R := by
      calc Y * Y = R.Rᴴ * X * (R.R * R.Rᴴ) * X * R.R := by simp only [Y,Matrix.mul_assoc]
        _ = _ := by rw [R.unit_right,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [map_mul,← h₁]
    noncomm_ring
  unfold drift
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖Y * (Y - X)‖ ≤ ‖E‖ * ‖Y - X‖ := (norm_mul_le _ _).trans (by gcongr)
  have h₂ : ‖(Y - X) * X‖ ≤ ‖Y - X‖ * ‖E‖ := (norm_mul_le _ _).trans (by gcongr)
  calc _ ≤ ‖E‖ * ‖Y - X‖ + ‖Y - X‖ * ‖E‖ := add_le_add h₁ h₂
    _ = _ := by ring

open Train in
/-- **The norm of a vector seen by the register.** If a traceless Hermitian observable of the
register approximates a physical vector, then the square of the norm of this vector is close to
the normalized trace of the square of the observable. -/
theorem register_cost [NeZero d] (η : Bond d) (β : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d} (T : Train η R),
        T.FixedEnds → T.B ≤ 1 → ∀ (G : GibbsLimit η β) {E : Matrix α α ℂ} {z : G.form.H},
        Eᴴ = E → ntr E = 0 → T.Approximates G (register d E) z 0 → ∀ {l : ℕ}, 1 ≤ l →
        |‖z‖^2 - (ntr (E*E)).re| ≤
          2*C*((1/2)^l + T.B)*‖E‖^2 + 3*(K*l+2)*(drift R E * ‖E‖) := by
  obtain ⟨K,hK,C,hC,h⟩ := register_state η β
  refine ⟨K,hK,C,hC,?_⟩
  intro α _ _ _ R T hT hB G E z hE hz ha l hl
  have ht := ha.pairing ha
  rw [inner_self_eq_norm_sq_to_K] at ht
  have hr := (Complex.continuous_re.tendsto _).comp ht
  have he : ((RCLike.ofReal ‖z‖ : ℂ)^2).re = ‖z‖^2 := by
    rw [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
  rw [he] at hr
  refine le_of_tendsto ((hr.sub_const _).abs) ?_
  filter_upwards [eventually_ge_atTop (K*l)] with n hn
  have h₁ := h T hT hB (E*E) hl hn
  have h₂ := h T hT hB E hl hn
  rw [hz,sub_zero] at h₂
  have h₃ : ‖gibbs (T.centre n) β (register d E n)‖ ≤ ‖E‖ :=
    (norm_gibbs_le _ _ _ (T.centre_herm n)).trans (register_norm E n)
  have hs : (register d E n)ᴴ * register d E n = register d (E*E) n := by
    rw [register,conjTranspose_auxHom,hE,register,map_mul]
  have hc : (register d E n)ᴴ = register d E n := by rw [register,conjTranspose_auxHom,hE]
  have h₄ : ‖covariance (T.centre n) (register d E n) (register d E n) β - ntr (E*E)‖ ≤
      ‖gibbs (T.centre n) β (register d (E*E) n) - ntr (E*E)‖ +
        ‖gibbs (T.centre n) β (register d E n)‖ * ‖gibbs (T.centre n) β (register d E n)‖ := by
    rw [covariance,connected,hs,hc,sub_right_comm,← norm_mul]
    exact norm_sub_le _ _
  have hd := drift_nonneg R E
  have hB₀ := (T.local_term 0 false).nonneg
  have hE₂ : ‖E*E‖ ≤ ‖E‖^2 := by rw [pow_two]; exact norm_mul_le _ _
  have h₅ : ‖gibbs (T.centre n) β (register d (E*E) n) - ntr (E*E)‖ ≤
      C*((1/2)^l + T.B)*‖E‖^2 + (K*l+2)*(2*‖E‖*drift R E) :=
    h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hE₂ (by positivity))
      (mul_le_mul_of_nonneg_left (drift_square R E) (by positivity)))
  have h₆ : ‖gibbs (T.centre n) β (register d E n)‖ * ‖gibbs (T.centre n) β (register d E n)‖ ≤
      (C*((1/2)^l + T.B)*‖E‖ + (K*l+2)*drift R E) * ‖E‖ :=
    mul_le_mul h₂ h₃ (norm_nonneg _) ((norm_nonneg _).trans h₂)
  have h₇ : |(covariance (T.centre n) (register d E n) (register d E n) β).re - (ntr (E*E)).re| ≤
      ‖covariance (T.centre n) (register d E n) (register d E n) β - ntr (E*E)‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  refine h₇.trans (h₄.trans ((add_le_add h₅ h₆).trans (le_of_eq ?_)))
  ring

end Kpz.ThermalTransport
