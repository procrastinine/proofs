module

public import Mbl.Counting.EnergySchmidtTransfer

/-!
# Orthonormal families and mean Schmidt weight

The finite family hypothesis does not require constructing a basis of
quasimodes. An orthonormal family can be extended without changing the
specified columns. A second estimate works directly with the mean
Schmidt weight and mean residual of a full basis.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.EnergySchmidt

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {L R I J : Type*} [Fintype L] [Fintype R] [Fintype I] [Fintype J]
    [DecidableEq L] [DecidableEq R]
    {P : I → Matrix L L ℂ} {Q : J → Matrix R R ℂ}
    {H U : Matrix (L × R) (L × R) ℂ} {T r b η a β : ℝ}

section Family

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- A family indexed by a subset of the ambient labels extends to
a full unitary without a choice of preferred energy eigenbasis. -/
theorem extend_columns (S : Finset K) (W : Matrix K K ℂ)
    (ho : Orthonormal ℂ ((S : Set K).domRestrict
      (fun k => (WithLp.toLp 2 (W.col k) : EuclideanSpace ℂ K)))) :
    ∃ V ∈ unitary (Matrix K K ℂ), ∀ k ∈ S, V.col k = W.col k := by
  obtain ⟨e,he⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun K ℂ).toBasis.toMatrix e.toBasis,
    (EuclideanSpace.basisFun K ℂ).toMatrix_orthonormalBasis_mem_unitary e,?_⟩
  intro k hk
  exact congrArg (WithLp.ofLp (p := 2)) (he k hk)

end Family

/-- An orthonormal collection occupying at least fraction β, with
residuals at most η and squared largest Schmidt weights at least a.
Only the selected columns are constrained. -/
def Many (H : Matrix (L × R) (L × R) ℂ) (a β η : ℝ) : Prop :=
  ∃ (U : Matrix (L × R) (L × R) ℂ) (E : L × R → ℝ) (S : Finset (L × R)),
    U ∈ unitary (Matrix (L × R) (L × R) ℂ) ∧
    β ≤ (S.card : ℝ) / (Fintype.card (L × R) : ℝ) ∧
    (∀ k ∈ S, size (H *ᵥ U.col k - (E k : ℂ) • U.col k) ≤ η) ∧
    (∀ k ∈ S, a ≤ ‖column U k‖^2)

theorem many_of_orthonormal (S : Finset (L × R))
    (ho : Orthonormal ℂ ((S : Set (L × R)).domRestrict
      (fun k => (WithLp.toLp 2 (U.col k) : EuclideanSpace ℂ (L × R)))))
    (hβ : β ≤ (S.card : ℝ) / (Fintype.card (L × R) : ℝ))
    (E : L × R → ℝ)
    (he : ∀ k ∈ S, size (H *ᵥ U.col k - (E k : ℂ) • U.col k) ≤ η)
    (hs : ∀ k ∈ S, a ≤ ‖column U k‖^2) : Many H a β η := by
  obtain ⟨V,hV,hc⟩ := extend_columns S U ho
  refine ⟨V,E,S,hV,hβ,fun k hk => ?_,fun k hk => ?_⟩
  · rw [hc k hk]
    exact he k hk
  · have h : column V k = column U k := by
      ext i j
      exact congrFun (hc k hk) (i,j)
    rw [h]
    exact hs k hk

/-- Mean of the largest squared Schmidt weights of the columns. -/
def meanWeight (U : Matrix (L × R) (L × R) ℂ) :=
  (∑ k, ‖column U k‖^2) / (Fintype.card (L × R) : ℝ)

/-- A basis with small average energy residual and large mean
Schmidt weight. Neither condition is required column by column. -/
def LargeMean (H : Matrix (L × R) (L × R) ℂ) (a η : ℝ) : Prop :=
  ∃ (U : Matrix (L × R) (L × R) ℂ) (E : L × R → ℝ),
    U ∈ unitary (Matrix (L × R) (L × R) ℂ) ∧
    meanResidual H U E ≤ η ∧ a ≤ meanWeight U

private lemma scalar_loss {x d r b T : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < r) :
    x^2 ≤ max ((max (x - (b+d)/r) 0)^2 - d*T/4) 0 + d*T/4 + 2*(b+d)/r := by
  let v := max (x - (b+d)/r) 0
  have he : x^2 ≤ (max (x - (b+d)/r) 0)^2 + 2*((b+d)/r) := by
    have h : 0 ≤ (b+d)/r := by positivity
    by_cases h₀ : 0 ≤ x - (b+d)/r
    · rw [max_eq_left h₀]
      nlinarith [mul_le_of_le_one_left h hx]
    · change x^2 ≤ v^2 + _
      nlinarith [sq_nonneg v]
  rw [← mul_div_assoc] at he
  linarith [le_max_left ((max (x - (b+d)/r) 0)^2 - d*T/4) 0]

variable [Nonempty L] [Nonempty R] [Nonempty J]

/-- A distribution-free linear loss in the mean residual. A small
number of inaccurate columns is harmless even if they have no
Schmidt information. -/
theorem mean_bound (hH : H.IsHermitian) (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (hb : ‖H - separated P Q m n‖ ≤ b)
    (hU : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (hT : 0 < T) (hr : 0 < r) (E : L × R → ℝ) :
    meanWeight U ≤
      √(2 * triangular (fun t => inRange (fun i => P i ⊗ₖ (1 : Matrix R R ℂ))
        m H t (2*r)) T) + meanResidual H U E*T/4 + 2*(b+meanResidual H U E)/r := by
  let d := fun k => size (H *ᵥ U.col k - (E k : ℂ) • U.col k)
  let f := fun k => max ((max (‖column U k‖ - (b+d k)/r) 0)^2 - d k*T/4) 0
  have ht := quasimode_average_bound f (columns hH hp hq m n hb hU hT hr E)
  have h (k : L × R) : ‖column U k‖^2 ≤ f k + d k*T/4 + 2*(b+d k)/r := by
    have hu : ‖column U k‖ ≤ 1 := le_of_sq_le_sq
      ((opNorm_le_frob _).trans_eq ((column_unit hU _).trans (one_pow _).symm))
      zero_le_one
    exact scalar_loss (norm_nonneg _) hu ((norm_nonneg _).trans hb) (size_nonneg _) hr
  have hd : 0 < (Fintype.card (L × R) : ℝ) := by positivity
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun k _ => h k) hd.le) ?_
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add ht le_rfl) le_rfl)
  simp only [sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,
    ← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,meanResidual]
  unfold d
  field_simp

/-- The mean criterion yields a transfer probability at least a²/8
at times with ηT ≤ a and on a fixed interval independent of volume. -/
theorem mean_lower (hH : H.IsHermitian) (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (hb : ‖H - separated P Q m n‖ ≤ b)
    (hT : 0 < T) (ha : 0 < a) (hη : η ≤ 1) (hw : η*T ≤ a)
    (hl : LargeMean H a η) :
    a^2 / 8 ≤ triangular (fun t => inRange (fun i => P i ⊗ₖ (1 : Matrix R R ℂ))
      m H t (16*(1+b)/a)) T := by
  obtain ⟨U,E,hU,hd,hWeight⟩ := hl
  have hb₀ := (norm_nonneg _).trans hb
  have hr : 0 < 8*(1+b)/a := by positivity
  have ht := hWeight.trans (mean_bound hH hp hq m n hb hU hT hr E)
  rw [show 2*(8*(1+b)/a) = 16*(1+b)/a by ring] at ht
  have he : 2*(b+meanResidual H U E)/(8*(1+b)/a) ≤ a/4 := by
    refine (div_le_iff₀ hr).mpr ?_
    rw [show a/4*(8*(1+b)/a) = 2*(1+b) by field_simp; ring]
    linarith
  have hh := (mul_le_mul_of_nonneg_right hd hT.le).trans hw
  have hs : a/2 ≤ √(2 * triangular (fun t => inRange (fun i =>
      P i ⊗ₖ (1 : Matrix R R ℂ)) m H t (16*(1+b)/a)) T) := by linarith
  have hu := pow_le_pow_left₀ (by positivity) hs 2
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (triangular_inRange_nonneg _ _ _ _ hT))] at hu
  linarith

end Mbl.Counting.EnergySchmidt
