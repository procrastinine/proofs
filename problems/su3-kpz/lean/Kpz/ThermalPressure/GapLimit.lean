import Kpz.Profile.ScatterNearExchange

/-!
# Iterated transport in the limit of large width

We consider sequences of matrices of growing size, and call two sequences
near when the normalized Hilbert–Schmidt norm of their difference tends to
zero. A sequence of unitary matrices `M` moves the matrices `X j` to
`X (j+1)`, and its real part is almost a function of a hermitian matrix `B`
that almost commutes with all of them. Suppose also that the first change of
`X` with the rapidity has the form given by the exchange relation. Then the
third differences of the sequence `X j` tend to zero.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Filter Topology Kpz.CurrentBound Kpz.Rows.Gate Kpz.Profile Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.Kernel

section Norms
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The norm of a product is controlled by the product with the square of the second factor. -/
lemma hs_root (A N : Matrix ι ι ℂ) :
    normalizedHS (A*N)^2 ≤ normalizedHS A * normalizedHS (A*(N*Nᴴ)) := by
  have h : tauA ((A*N)ᴴ * (A*N)) = tauA (Aᴴ * (A*(N*Nᴴ))) := by
    unfold tauA
    congr 1
    rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [normalizedHS_sq,h]
  refine (Complex.re_le_norm _).trans ((norm_tauA_mul_le _ _).trans_eq ?_)
  rw [hs_adjoint]

lemma hs_sq_star (A : Matrix ι ι ℂ) : normalizedHS A^2 = (tauA (A*Aᴴ)).re := by
  rw [← hs_adjoint,normalizedHS_sq,conjTranspose_conjTranspose]

/-- A hermitian matrix with a real shift in the imaginary direction. -/
lemma hs_shift {B : Matrix ι ι ℂ} (hB : Bᴴ = B) (A : Matrix ι ι ℂ) (ω : ℝ) :
    normalizedHS (A*B) ≤ normalizedHS (A*((ω:ℂ) • 1 + Complex.I • B)) := by
  refine le_of_sq_le_sq ?_ (normalizedHS_nonneg _)
  have h : A*((ω:ℂ) • 1 + Complex.I • B) * (A*((ω:ℂ) • 1 + Complex.I • B))ᴴ =
      ((ω^2:ℝ):ℂ) • (A*Aᴴ) + A*B*(A*B)ᴴ := by
    simp only [conjTranspose_mul,conjTranspose_add,conjTranspose_smul,hB,
      Complex.star_def,Complex.conj_ofReal,Complex.conj_I,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,smul_add,smul_smul,
      Matrix.mul_assoc]
    push_cast
    rw [show -Complex.I * Complex.I = 1 by rw [neg_mul,Complex.I_mul_I,neg_neg]]
    module
  rw [hs_sq_star,hs_sq_star (A*(_+_)),h]
  have e : tauA (((ω^2:ℝ):ℂ) • (A*Aᴴ) + A*B*(A*B)ᴴ) =
      ((ω^2:ℝ):ℂ) * tauA (A*Aᴴ) + tauA (A*B*(A*B)ᴴ) := by
    unfold tauA; rw [trace_add,trace_smul,smul_eq_mul]; ring
  rw [e,Complex.add_re,Complex.re_ofReal_mul,← hs_sq_star A]
  have := mul_nonneg (sq_nonneg ω) (sq_nonneg (normalizedHS A))
  linarith

end Norms

section Sequences
variable {κ : ℕ → Type} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)]

/-- Matrices of varying size. -/
abbrev Matrices (κ : ℕ → Type) := ∀ k, Matrix (κ k) (κ k) ℂ

/-- The norms, multiplied by a sequence of numbers, tend to zero. -/
def Small (r : ℕ → ℝ) (A : Matrices κ) : Prop :=
  Tendsto (fun k => r k * normalizedHS (A k)) atTop (𝓝 0)

/-- The operator norms are bounded. -/
def Tame (A : Matrices κ) : Prop := ∃ C, ∀ k, ‖A k‖ ≤ C

/-- The normalized Hilbert–Schmidt norms are bounded. -/
def Limited (A : Matrices κ) : Prop := ∃ C, ∀ k, normalizedHS (A k) ≤ C

variable {r : ℕ → ℝ} {A B T U : Matrices κ}

lemma Small.of_le (hr : ∀ k, 0 ≤ r k) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ k, r k * normalizedHS (A k) ≤ f k) : Small r A :=
  squeeze_zero (fun k => mul_nonneg (hr k) (normalizedHS_nonneg _)) h hf

lemma Small.zero : Small r (0 : Matrices κ) := by
  have h : (fun k => r k * normalizedHS ((0 : Matrices κ) k)) = fun _ => 0 := by
    funext k
    have : normalizedHS (0 : Matrix (κ k) (κ k) ℂ) = 0 := by
      have := hs_smul 0 (0 : Matrix (κ k) (κ k) ℂ)
      rwa [zero_smul,norm_zero,zero_mul] at this
    rw [Pi.zero_apply,this,mul_zero]
  unfold Small
  rw [h]
  exact tendsto_const_nhds

lemma Small.add (hr : ∀ k, 0 ≤ r k) (h : Small r A) (h' : Small r B) : Small r (A+B) := by
  refine Small.of_le hr (by simpa using Tendsto.add h h') fun k => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (normalizedHS_add_le _ _) (hr k)

lemma Small.neg (h : Small r A) : Small r (-A) := by
  unfold Small at *
  refine h.congr fun k => ?_
  rw [Pi.neg_apply,hs_neg]

lemma Small.sub (hr : ∀ k, 0 ≤ r k) (h : Small r A) (h' : Small r B) : Small r (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add hr h'.neg

lemma Small.mul_left (hr : ∀ k, 0 ≤ r k) (hT : Tame T) (h : Small r A) : Small r (T*A) := by
  obtain ⟨C,hC⟩ := hT
  refine Small.of_le hr (by simpa using Tendsto.const_mul C h) fun k => ?_
  calc
    _ ≤ r k * (C * normalizedHS (A k)) := mul_le_mul_of_nonneg_left ((hs_mul_left _ _).trans
      (mul_le_mul_of_nonneg_right (hC k) (normalizedHS_nonneg _))) (hr k)
    _ = _ := by ring

lemma Small.mul_right (hr : ∀ k, 0 ≤ r k) (hT : Tame T) (h : Small r A) : Small r (A*T) := by
  obtain ⟨C,hC⟩ := hT
  refine Small.of_le hr (by simpa using Tendsto.const_mul C h) fun k => ?_
  calc
    _ ≤ r k * (normalizedHS (A k) * C) := mul_le_mul_of_nonneg_left ((hs_mul_right _ _).trans
      (mul_le_mul_of_nonneg_left (hC k) (normalizedHS_nonneg _))) (hr k)
    _ = _ := by ring

lemma Tame.mul (h : Tame T) (h' : Tame U) : Tame (T*U) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨C',hC'⟩ := h'
  exact ⟨C*C',fun k => (norm_mul_le _ _).trans (mul_le_mul (hC k) (hC' k) (norm_nonneg _)
    ((norm_nonneg _).trans (hC k)))⟩

lemma Tame.add (h : Tame T) (h' : Tame U) : Tame (T+U) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨C',hC'⟩ := h'
  exact ⟨C+C',fun k => (norm_add_le _ _).trans (add_le_add (hC k) (hC' k))⟩

lemma Tame.star (h : Tame T) : Tame (star T) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun k => ?_⟩
  change ‖(T k)ᴴ‖ ≤ C
  rw [Matrix.l2_opNorm_conjTranspose]
  exact hC k

/-- Two sequences whose difference tends to zero. -/
def Near (A B : Matrices κ) : Prop := Small 1 (A-B)

private lemma one_nonneg' (k : ℕ) : 0 ≤ (1 : ℕ → ℝ) k := zero_le_one

namespace Near
variable {D : Matrices κ}

lemma refl (A : Matrices κ) : Near A A := by unfold Near; rw [sub_self]; exact .zero

lemma symm (h : Near A B) : Near B A := by unfold Near; rw [← neg_sub]; exact Small.neg h

lemma trans (h : Near A B) (h' : Near B D) : Near A D := by
  unfold Near
  rw [show A-D = (A-B)+(B-D) by abel]
  exact Small.add one_nonneg' h h'

instance : Trans (Near (κ:=κ)) Near Near := ⟨trans⟩

lemma add {A' B' : Matrices κ} (h : Near A B) (h' : Near A' B') : Near (A+A') (B+B') := by
  unfold Near
  rw [show A+A'-(B+B') = (A-B)+(A'-B') by abel]
  exact Small.add one_nonneg' h h'

lemma sub {A' B' : Matrices κ} (h : Near A B) (h' : Near A' B') : Near (A-A') (B-B') := by
  unfold Near
  rw [show A-A'-(B-B') = (A-B)-(A'-B') by abel]
  exact Small.sub one_nonneg' h h'

lemma neg (h : Near A B) : Near (-A) (-B) := by
  unfold Near
  rw [show -A- -B = -(A-B) by abel]
  exact Small.neg h

lemma left (h : Near A B) (hT : Tame T) : Near (T*A) (T*B) := by
  unfold Near
  rw [← mul_sub]
  exact Small.mul_left one_nonneg' hT h

lemma right (h : Near A B) (hT : Tame T) : Near (A*T) (B*T) := by
  unfold Near
  rw [← sub_mul]
  exact Small.mul_right one_nonneg' hT h

lemma of_eq (h : A = B) : Near A B := h ▸ refl A

lemma small (h : Near A 0) : Small 1 A := by unfold Near at h; rwa [sub_zero] at h

lemma halve (h : Near A (-A)) : Near A 0 := by
  have h₂ : Small 1 (A+A) := by unfold Near at h; rwa [sub_neg_eq_add] at h
  unfold Near
  rw [sub_zero]
  unfold Small at *
  have h₃ := h₂.const_mul (1/2)
  rw [mul_zero] at h₃
  refine h₃.congr fun k => ?_
  have : normalizedHS (A k + A k) = 2 * normalizedHS (A k) := by
    rw [← two_smul ℂ,hs_smul]; norm_num
  rw [Pi.add_apply,this]
  simp

end Near

/-- If the product with the square of a matrix tends to zero, so does the product. -/
lemma near_root {N : Matrices κ} (hA : Limited A) (h : Near (A*(N*star N)) 0) : Near (A*N) 0 := by
  obtain ⟨C,hC⟩ := hA
  have h₁ := h.small
  unfold Near
  rw [sub_zero]
  have hsq : Tendsto (fun k => (normalizedHS ((A*N) k))^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) (by simpa using Tendsto.const_mul C h₁)
    refine (hs_root (A k) (N k)).trans ?_
    exact mul_le_mul_of_nonneg_right (hC k) (normalizedHS_nonneg _)
  unfold Small
  have h₂ := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h₂
  refine h₂.congr fun k => ?_
  rw [Function.comp_apply,Real.sqrt_sq (normalizedHS_nonneg _),Pi.one_apply,one_mul]

lemma Limited.sub (h : Limited A) (h' : Limited B) : Limited (A-B) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨C',hC'⟩ := h'
  exact ⟨C+C',fun k => (hs_sub _ _).trans (add_le_add (hC k) (hC' k))⟩

/-- A unitary sequence that moves a sequence of matrices, with the relations of its hermitian and
skew parts to a hermitian sequence that almost commutes with the matrices moved. -/
structure Moving (M B Q : Matrices κ) (X : ℕ → Matrices κ) : Prop where
  unit : star M * M = 1
  unit' : M * star M = 1
  tame : Tame M
  spin : Tame B
  twist : Tame Q
  first : M * B = B * star M + Q
  second : B * M = star M * B + Q
  move : ∀ j, Near (M * X j) (X (j+1) * M)
  still : ∀ j, Near (X j * B) (B * X j)
  still' : ∀ j, Near (X j * Q) (Q * X j)
  real : ∀ j, Near (X j * (M + star M)) ((M + star M) * X j)

/-- The differences of consecutive terms. -/
def step (X : ℕ → Matrices κ) (j : ℕ) : Matrices κ := X j - X (j+1)

namespace Moving
variable {M Q : Matrices κ} {X : ℕ → Matrices κ} (h : Moving M B Q X)
include h

lemma back (j : ℕ) : Near (X j * star M) (star M * X (j+1)) := by
  have h₁ := ((h.move j).left h.tame.star).right h.tame.star
  have e₁ : star M * (M * X j) * star M = X j * star M := by rw [← mul_assoc,h.unit,one_mul]
  have e₂ : star M * (X (j+1) * M) * star M = star M * X (j+1) := by
    rw [mul_assoc,mul_assoc,h.unit',mul_one]
  rwa [e₁,e₂] at h₁

/-- The differences move in the same way. -/
lemma steps : Moving M B Q (step X) where
  unit := h.unit
  unit' := h.unit'
  tame := h.tame
  spin := h.spin
  twist := h.twist
  first := h.first
  second := h.second
  move j := by unfold step; rw [mul_sub,sub_mul]; exact (h.move j).sub (h.move (j+1))
  still j := by unfold step; rw [mul_sub,sub_mul]; exact (h.still j).sub (h.still (j+1))
  still' j := by unfold step; rw [mul_sub,sub_mul]; exact (h.still' j).sub (h.still' (j+1))
  real j := by unfold step; rw [mul_sub,sub_mul]; exact (h.real j).sub (h.real (j+1))

/-- The unitary acts on a difference as its inverse acts on the preceding one. -/
lemma turn (j : ℕ) : Near (step X (j+1) * M) (step X j * star M) := by
  have h₁ := h.real (j+1)
  have h₂ : Near ((M + star M) * X (j+1)) (X (j+2) * M + X j * star M) := by
    rw [add_mul]
    exact (h.move (j+1)).add (h.back j).symm
  have h₃ := h₁.trans h₂
  unfold Near step at *
  rw [show X (j+1) * (M + star M) - (X (j+2) * M + X j * star M) =
    (X (j+1) - X (j+1+1)) * M - (X j - X (j+1)) * star M by noncomm_ring] at h₃
  exact h₃

/-- Second differences anticommute with the hermitian matrix after the unitary is applied. -/
lemma anti (j : ℕ) : Near (step (step X) (j+1) * (M*B)) (-(step (step X) (j+1) * (B*M))) := by
  let Y := step X
  have y := h.steps
  have h₁ : Near (Y (j+2) * (M*B)) (Y (j+1) * (B*M) + Y (j+1) * Q) := by
    have a₁ : Near (Y (j+2) * (M*B)) (M * (Y (j+1) * B)) := by
      have := (y.move (j+1)).symm.right h.spin
      simpa only [mul_assoc] using this
    have a₂ : Near (M * (Y (j+1) * B)) (M * (B * Y (j+1))) := (y.still (j+1)).left h.tame
    have a₃ : M * (B * Y (j+1)) = B * (star M * Y (j+1)) + Q * Y (j+1) := by
      rw [← mul_assoc,h.first,add_mul,mul_assoc]
    have a₄ : Near (B * (star M * Y (j+1))) (B * (Y j * star M)) := (y.back j).symm.left h.spin
    have a₅ : Near (B * (Y j * star M)) (B * (Y (j+1) * M)) := (h.turn j).symm.left h.spin
    have a₆ : Near (B * (Y (j+1) * M)) (Y (j+1) * (B * M)) := by
      have := (y.still (j+1)).symm.right h.tame
      simpa only [mul_assoc] using this
    refine (a₁.trans a₂).trans ?_
    rw [a₃]
    exact ((a₄.trans a₅).trans a₆).add (y.still' (j+1)).symm
  have h₂ : Near (Y (j+1) * (M*B)) (Y (j+2) * (B*M) + Y (j+1) * Q) := by
    rw [h.first,mul_add]
    refine Near.add ?_ (Near.refl _)
    have b₁ : Near (Y (j+1) * (B * star M)) (B * (Y (j+1) * star M)) := by
      have := (y.still (j+1)).right h.tame.star
      simpa only [mul_assoc] using this
    have b₂ : Near (B * (Y (j+1) * star M)) (B * (Y (j+2) * M)) := (h.turn (j+1)).symm.left h.spin
    have b₃ : Near (B * (Y (j+2) * M)) (Y (j+2) * (B * M)) := by
      have := (y.still (j+2)).symm.right h.tame
      simpa only [mul_assoc] using this
    exact (b₁.trans b₂).trans b₃
  have h₃ := h₂.sub h₁
  unfold Near at *
  rw [show Y (j+1) * (M*B) - Y (j+2) * (M*B) - (Y (j+2) * (B*M) + Y (j+1) * Q -
    (Y (j+1) * (B*M) + Y (j+1) * Q)) = (Y (j+1) - Y (j+1+1)) * (M*B) -
      -((Y (j+1) - Y (j+1+1)) * (B*M)) by noncomm_ring] at h₃
  exact h₃

lemma anti_back (j : ℕ) :
    Near (step (step X) (j+1) * (B * star M)) (-(step (step X) (j+1) * (star M * B))) := by
  let Z := step (step X)
  have z := h.steps.steps
  have h₁ : Near (Z (j+1) * star M) (Z (j+2) * M) := (h.steps.turn (j+1)).symm
  have b₁ : Near (Z (j+1) * (B * star M)) (B * (Z (j+1) * star M)) := by
    have := (z.still (j+1)).right h.tame.star
    simpa only [mul_assoc] using this
  have b₂ : Near (B * (Z (j+2) * M)) (Z (j+2) * (B * M)) := by
    have := (z.still (j+2)).symm.right h.tame
    simpa only [mul_assoc] using this
  have b₃ : Near (Z (j+2) * (B*M)) (-(Z (j+2) * (M*B))) := by
    have := (h.anti (j+1)).symm.neg
    rwa [neg_neg] at this
  have b₄ : Near (-(Z (j+2) * (M*B))) (-(Z (j+1) * (star M * B))) := by
    have := (h₁.symm.right h.spin).neg
    simpa only [mul_assoc] using this
  exact (((b₁.trans (h₁.left h.spin)).trans b₂).trans b₃).trans b₄

/-- The third differences tend to zero when the first change with the rapidity is a bounded matrix
that almost commutes with the hermitian matrix. -/
theorem steady {E Ω R : Matrices κ} {ω : ℕ → ℝ} (j : ℕ) (hB : star B = B)
    (hΩ : ∀ k, Ω k = (ω k : ℂ) • 1 + Complex.I • B k) (hω : Tame Ω)
    (hE : Near (step (step X) (j+1) * Ω) (E * M)) (hEB : Near (E*B) (B*E))
    (hR : (M-1) * star (M-1) = R) (hRB : ∀ A : Matrices κ, Limited A → Near (A*B) 0 → Near (A*R) 0)
    (hX : Limited (step (step X) (j+1))) (hEl : Limited E) :
    Near (step (step X) (j+2)) (step (step X) (j+1)) := by
  let Z := step (step X)
  have z := h.steps.steps
  have hΩB : Ω * B = B * Ω := by
    funext k
    change Ω k * B k = B k * Ω k
    rw [hΩ,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  have hM1 : Tame (M-1) := by
    obtain ⟨C,hC⟩ := h.tame
    refine ⟨C+‖(1:ℂ)‖,fun k => (norm_sub_le _ _).trans (add_le_add (hC k) ?_)⟩
    rw [Pi.one_apply,norm_one,norm_one]
  have hZΩ : Near (Z (j+1) * Ω) (Ω * Z (j+1)) := by
    have hs := (z.still (j+1)).left (T:=fun _ => Complex.I • 1) ⟨1,fun k => by
      rw [norm_smul,Complex.norm_I,one_mul,norm_one]⟩
    unfold Near at *
    refine (congrArg (Small 1) ?_).mp hs
    funext k
    change Complex.I • 1 * (Z (j+1) k * B k) - Complex.I • 1 * (B k * Z (j+1) k) =
      Z (j+1) k * Ω k - Ω k * Z (j+1) k
    rw [hΩ]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
    abel
  -- the first change commutes and anticommutes with the hermitian matrix
  have e₁ : Near E (Z (j+1) * Ω * star M) := by
    have := hE.symm.right h.tame.star
    rwa [mul_assoc E,h.unit',mul_one] at this
  have e₂ : Near (B*E) (-(E*B)) := by
    calc
      Near (B*E) (B * (Z (j+1) * Ω * star M)) := e₁.left h.spin
      Near _ (Z (j+1) * (Ω * (B * star M))) := by
        have := (z.still (j+1)).symm.right (hω.mul h.tame.star)
        rw [show B * (Z (j+1) * Ω * star M) = B * Z (j+1) * (Ω * star M) by simp only [mul_assoc],
          show Z (j+1) * (Ω * (B * star M)) = Z (j+1) * B * (Ω * star M) by
            rw [← mul_assoc Ω,hΩB]; simp only [mul_assoc]]
        exact this
      Near _ (Ω * (Z (j+1) * (B * star M))) := by
        have := hZΩ.right (h.spin.mul h.tame.star)
        simpa only [mul_assoc] using this
      Near _ (Ω * -(Z (j+1) * (star M * B))) := (h.anti_back j).left hω
      Near _ (-(Z (j+1) * Ω * star M * B)) := by
        have := (hZΩ.symm.right (h.tame.star.mul h.spin)).neg
        rw [mul_neg]
        simpa only [mul_assoc] using this
      Near _ (-(E*B)) := (e₁.symm.right h.spin).neg
  have e₃ : Near (E*B) 0 := (hEB.trans e₂).halve
  have e₄ : Near (E*(M-1)) 0 := near_root hEl (by rw [hR]; exact hRB E hEl e₃)
  have e₅ : Near (Z (j+1) * Ω) E := by
    refine hE.trans ?_
    have := e₄.add (Near.refl E)
    rwa [mul_sub,mul_one,sub_add_cancel,zero_add] at this
  -- the second difference is annihilated by the hermitian matrix
  have f₁ : Near (Z (j+1) * B * Ω) 0 := by
    have := (e₅.right h.spin).trans e₃
    rwa [mul_assoc,hΩB,← mul_assoc] at this
  have f₂ : Near (Z (j+1) * (B * star B)) 0 := by
    rw [hB,← mul_assoc]
    have h₁ := f₁.small
    unfold Near
    rw [sub_zero]
    refine Small.of_le one_nonneg' h₁ fun k => ?_
    rw [Pi.one_apply,one_mul]
    change normalizedHS (Z (j+1) k * B k * B k) ≤ 1 * normalizedHS (Z (j+1) k * B k * Ω k)
    rw [hΩ,one_mul]
    exact hs_shift (congrFun hB k) _ _
  have f₃ : Near (Z (j+1) * B) 0 := near_root hX f₂
  have f₄ : Near (Z (j+1) * (M-1)) 0 := near_root hX (by rw [hR]; exact hRB _ hX f₃)
  have f₅ : Near (Z (j+1) * M) (Z (j+1)) := by
    have := f₄.add (Near.refl (Z (j+1)))
    rwa [mul_sub,mul_one,sub_add_cancel,zero_add] at this
  have f₆ : Near (Z (j+1) * star M) (Z (j+1)) := by
    have := f₅.symm.right h.tame.star
    rwa [mul_assoc,h.unit',mul_one] at this
  have f₇ : Near (Z (j+2) * M) (Z (j+1)) := (h.steps.turn (j+1)).trans f₆
  have f₈ := f₇.right h.tame.star
  rw [mul_assoc,h.unit',mul_one] at f₈
  exact f₈.trans f₆

end Moving

/-! ### Bounds for sequences and periodic sequences -/

lemma near_of_le {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (h : ∀ k, normalizedHS (A k - B k) ≤ f k) :
    Near A B :=
  Small.of_le one_nonneg' hf fun k => by
    rw [Pi.one_apply,one_mul]; exact h k

lemma Near.bound (h : Near A B) : Tendsto (fun k => normalizedHS (A k - B k)) atTop (𝓝 0) := by
  refine Tendsto.congr (fun k => ?_) h
  rw [Pi.one_apply,one_mul,Pi.sub_apply]

lemma Near.scalar {c : ℕ → ℂ} {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) (h : Near A B) :
    Near (fun k => c k • A k) (fun k => c k • B k) := by
  refine near_of_le (f:=fun k => C * normalizedHS (A k - B k)) (by simpa using h.bound.const_mul C)
    fun k => ?_
  rw [← smul_sub,hs_smul]
  exact mul_le_mul_of_nonneg_right (hc k) (normalizedHS_nonneg _)

lemma near_vanish {c : ℕ → ℂ} (hc : Tendsto (fun k => ‖c k‖) atTop (𝓝 0)) (h : Limited A) :
    Near (fun k => c k • A k) 0 := by
  obtain ⟨C,hC⟩ := h
  refine near_of_le (f:=fun k => ‖c k‖ * C) (by simpa using hc.mul_const C) fun k => ?_
  rw [Pi.zero_apply,sub_zero,hs_smul]
  exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)

private lemma near_sum {F G : ℕ → Matrices κ} (h : ∀ j, Near (F j) (G j)) (N : ℕ) :
    Near (∑ j ∈ Finset.range N, F j) (∑ j ∈ Finset.range N, G j) := by
  induction N with
  | zero => rw [Finset.sum_range_zero,Finset.sum_range_zero]; exact Near.refl _
  | succ N ih => rw [Finset.sum_range_succ,Finset.sum_range_succ]; exact ih.add (h N)

/-- A periodic sequence whose differences do not change is constant. -/
lemma periodic_constant {F : ℕ → Matrices κ} {N : ℕ} (hN : 1 ≤ N) (hp : ∀ j, Near (F (j+N)) (F j))
    (hs : ∀ j, Near (step F (j+2)) (step F (j+1))) (j : ℕ) : Near (step F (j+1)) 0 := by
  have h₁ (j : ℕ) : Near (step F (j+1)) (step F 1) := by
    induction j with
    | zero => exact Near.refl _
    | succ j ih => exact (hs j).trans ih
  have h₂ : ∑ j ∈ Finset.range N, step F (j+1) = F 1 - F (1+N) := by
    have := Finset.sum_range_sub' (fun j => F (j+1)) N
    rw [add_comm 1 N]
    exact this
  have h₃ := near_sum h₁ N
  rw [h₂,Finset.sum_const,Finset.card_range] at h₃
  have h₄ : Near (F 1 - F (1+N)) 0 := by
    have := (Near.refl (F 1)).sub (hp 1)
    rwa [sub_self] at this
  have h₅ := (h₃.symm.trans h₄).scalar (c:=fun _ => (N:ℂ)⁻¹) (C:=‖(N:ℂ)⁻¹‖) fun _ => le_rfl
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e₁ : (fun k => (N:ℂ)⁻¹ • (N • step F 1) k) = step F 1 := by
    funext k
    rw [Pi.smul_apply,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have e₂ : (fun k => (N:ℂ)⁻¹ • (0 : Matrices κ) k) = 0 := by
    funext k; exact smul_zero _
  rw [e₁,e₂] at h₅
  exact (h₁ j).trans h₅

/-- A periodic sequence whose third differences vanish is constant. -/
theorem periodic_steady {F : ℕ → Matrices κ} {N : ℕ} (hN : 1 ≤ N) (hp : ∀ j, Near (F (j+N)) (F j))
    (hs : ∀ j, Near (step (step F) (j+2)) (step (step F) (j+1))) : Near (step F 0) 0 := by
  have hp' (j : ℕ) : Near (step F (j+N)) (step F j) := by
    have h := (hp j).sub (hp (j+1))
    rwa [show j+1+N = j+N+1 by omega] at h
  have h₁ := periodic_constant hN hp' hs
  have h₂ (j : ℕ) : Near (step F (j+2)) (step F (j+1)) := by
    have h := (Near.refl (step F (j+2))).add (h₁ j)
    rw [add_zero] at h
    have e : step F (j+2) + step (step F) (j+1) = step F (j+1) := by
      change step F (j+2) + (step F (j+1) - step F (j+1+1)) = _
      abel
    rw [e] at h
    exact h.symm
  have h₃ := periodic_constant hN hp h₂ (N-1)
  rw [Nat.sub_add_cancel hN] at h₃
  have h₄ := hp' 0
  rw [zero_add] at h₄
  exact h₄.symm.trans h₃

end Sequences

end Kpz.ThermalPressure.Kernel
