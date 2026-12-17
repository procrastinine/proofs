import Kpz.ModeExclusion.PulseMixed
import Kpz.Profile.WaveLagChannel

/-!
# Spatial transfer for scalar observations

We use the physical channel with no averaging over the last site.
Its dissipative quadratic form is an exact commutator norm. On the
invariant subspace, separation of the two radii gives a resolvent
estimate for sums of successive translates.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

/-- The empty-site transfer map, written linearly. -/
def channel (G : Gate ι d) : Mat ι →ₗ[ℂ] Mat ι where
  toFun A := G.Phi A 1 1
  map_add' A B := G.Phi_add A B 1 1
  map_smul' c A := G.Phi_smul c A 1 1

section

variable (G : Gate ι d) (A : Mat ι)

omit [Nonempty ι] [NeZero d] in
lemma channel_formula : channel G A = ptrS (G.Rᴴ * auxHom ι (Fin d) A * G.R) := by
  change G.Phi A 1 1 = _
  rw [Gate.Phi, map_one, Matrix.one_mul, Matrix.mul_one]

omit [Nonempty ι] in
lemma trace_channel : tauA (channel G A) = tauA A := G.tauA_Phi_one A

lemma channel_contraction : normalizedHS (channel G A) ≤ normalizedHS A := by
  let B := channel G A
  have he : normalizedHS B ^ 2 ≤ normalizedHS B * normalizedHS A := by
    rw [normalizedHS_sq]
    have h : tauA (Bᴴ * B) = tauA (auxHom ι (Fin d) Bᴴ * (G.Rᴴ*auxHom ι (Fin d) A*G.R)) := by
      rw [← tau_aux_partial, ← channel_formula]
    rw [h]
    refine (Complex.re_le_norm _).trans ((norm_tauA_mul_le _ _).trans_eq ?_)
    rw [Cut.norm_auxiliary,hs_adjoint,normalizedHS_conj G.unit_right,Cut.norm_auxiliary]
  by_cases h : normalizedHS B = 0
  · exact h.trans_le (normalizedHS_nonneg _)
  exact le_of_mul_le_mul_left (by rw [←sq]; exact he)
    (lt_of_le_of_ne (normalizedHS_nonneg _) (Ne.symm h))

lemma channel_form :
    normalizedHS (joint d A * G.R - G.R * joint d A)^2 =
      2 * (tauA (Aᴴ * (A - channel G A))).re := by
  let Z := auxHom ι (Fin d) A
  have he : normalizedHS (joint d A * G.R - G.R * joint d A) =
      normalizedHS (G.Rᴴ*Z*G.R - Z) := by
    rw [normalizedHS, ← hn_mul_unitary_left G.unit_right, Matrix.mul_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, G.unit_left, Matrix.one_mul]
    rfl
  rw [he,normalizedHS_sub_sq,normalizedHS_conj G.unit_right]
  have hz : normalizedHS Z ^ 2 = (tauA (Aᴴ*A)).re := by
    rw [show Z = _ from rfl, Cut.norm_auxiliary, normalizedHS_sq]
  have hp : tauA (Zᴴ * (G.Rᴴ*Z*G.R)) = tauA (Aᴴ * channel G A) := by
    rw [channel_formula, tau_aux_partial, conjTranspose_auxHom]
  rw [hp,hz,Matrix.mul_sub,tauA_sub,Complex.sub_re]
  ring

lemma channel_form_le :
    normalizedHS (joint d A * G.R - G.R * joint d A)^2 ≤
      2 * (normalizedHS A * normalizedHS (A - channel G A)) := by
  rw [channel_form]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Complex.re_le_norm _).trans ((norm_tauA_mul_le _ _).trans_eq (by rw [hs_adjoint]))

end

open RectangleModule

/-- An algebraic specification of the product with the width-r register
at zero rapidity, up to normalization and phase. -/
structure Product (G : Gate (ι × κ) d) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (v : ℝ) : Prop where
  factor : ∃ c : ℂ, ‖c‖ * halfWidth a s * Real.sqrt (halfWidth b t ^ 2 + v^2) = 1 ∧
    G.R = c • (frontAxis κ R * phase (backAxis ι W) v)

variable {G : Gate (ι × κ) d}

lemma Product.commutator (h : Product G R W v)
    (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)
    (hw : 2*halfWidth b t ≤ halfWidth a s) (hi : Invariant R W D) :
    normalizedHS (joint d D * frontAxis κ R - frontAxis κ R * joint d D) ≤
      2 * Real.sqrt (halfWidth b t ^ 2 + v^2) *
        normalizedHS (joint d D * G.R - G.R * joint d D) := by
  obtain ⟨c,hc,he⟩ := h.factor
  have hx := front_radius (κ := κ) R ha ha₁
  have hy := back_radius (ι := ι) W hb hb₁
  rw [he, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hs_smul, hx.factor_gap hi]
  let A := joint d D * frontAxis κ R - frontAxis κ R * joint d D
  have hh := hx.gap_right hy hw v A
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (norm_nonneg c)) (by positivity))
  exact le_of_eq (by
    have e := congrArg (fun z : ℝ => z * normalizedHS A) hc
    dsimp only [A] at e
    linarith only [e])

lemma Product.resolvent (h : Product G R W v)
    (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)
    (hw : 2*halfWidth b t ≤ halfWidth a s) (hi : Invariant R W D) (ht : tauA D = 0) :
    S.V.cT * normalizedHS D ≤ 4 * (halfWidth b t ^ 2 + v^2) *
      normalizedHS (D - channel G D) := by
  have h₁ := hi.poincare ht hS ha
  have h₂ := pow_le_pow_left₀ (normalizedHS_nonneg _) (h.commutator ha ha₁ hb hb₁ hw hi) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at h₂
  have h₃ := channel_form_le G D
  rcases (normalizedHS_nonneg D).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact mul_nonneg (by positivity) (normalizedHS_nonneg _)
  apply le_of_mul_le_mul_left _ hz
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ halfWidth b t ^ 2 + v^2)]

lemma Product.covariance (h : Product G R W v)
    (ha : a ≤ d) (hb : b ≤ d) (i j : Fin d) :
    Commute (totalAction (diagonalAction R.centered W.centered) i j) G.R := by
  let A := (auxHom ι κ).mapMatrix R.centered
  let B := (siteHom ι κ).mapMatrix W.centered
  have hi : Independent A B := fun p q k l => aux_site_comm _ _
  have hu : Brackets (A+B) A :=
    product_bracket_left ((R.evaluation ha).bracket.extend _) hi
  have hw : Brackets (A+B) B := by
    rw [add_comm]
    exact product_bracket_left ((W.evaluation hb).bracket.extend _) hi.symm
  obtain ⟨c, -, hc⟩ := h.factor
  rw [hc]
  exact ((total_commute hu i j).mul_right (comm_phase (total_commute hw i j) v)).smul_right _

lemma Product.channel (h : Product G R W v)
    (ha : a ≤ d) (hb : b ≤ d) (hi : Invariant R W D) :
    Invariant R W (channel G D) := by
  let A := diagonalAction R.centered W.centered
  have hw : Intertwines D A A := by
    apply flatten_intertwines
    unfold A diagonalAction
    rw [map_add]
    exact hi.eq
  have he : Intertwines (Quantum.channel G D) A A := by
    intro i j
    rw [channel_formula]
    refine (partial_commute (auxHom (ι × κ) (Fin d))
      (fun X => tau_aux_partial X _) (W := siteHom _ _ (definingSite d i j))
      ?_ (fun _ => (aux_site_comm _ _).symm)).eq
    have hc : Commute (totalAction A i j) G.R := h.covariance ha hb i j
    have hh := unitary_commute_adjoint hc G.unit_left
    have hu : Commute (auxHom (ι × κ) (Fin d) D) (totalAction A i j) :=
      ((show Commute D (A i j) from hw i j).map (auxHom (ι × κ) (Fin d))).add_right
        (aux_site_comm _ _)
    exact (hh.symm.mul_left hu).mul_left hc.symm
  rw [Invariant,frontAxis,backAxis, ← map_add]
  exact he.flatten_eq

lemma Product.partial (h : Product G R W v)
    (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)
    (hw : 2*halfWidth b t ≤ halfWidth a s) (hi : Invariant R W D) (ht : tauA D = 0)
    (m : ℕ) :
    S.V.cT * normalizedHS (∑ i ∈ range m, (Quantum.channel G)^[i] D) ≤
      8 * (halfWidth b t ^ 2 + v^2) * normalizedHS D := by
  let F := Quantum.channel G
  let Q (j : ℕ) := F^[j] D
  have he (n) : Invariant R W (Q n) ∧ tauA (Q n) = 0 ∧ normalizedHS (Q n) ≤ normalizedHS D := by
    induction n with
    | zero => exact ⟨hi, ht, le_rfl⟩
    | succ n ih =>
      rw [show Q (n+1) = Quantum.channel G (Q n) from Function.iterate_succ_apply' _ _ _,
        trace_channel]
      exact ⟨h.channel ha hb ih.1, ih.2.1, (channel_contraction G _).trans ih.2.2⟩
  have h₁ : Invariant R W (∑ i ∈ range m, Q i) := by
    rw [Invariant, joint, map_sum]
    exact Commute.sum_left _ _ _ fun i _ => (he i).1
  have h₂ : tauA (∑ i ∈ range m, Q i) = 0 := by
    rw [tauA, trace_sum, Finset.mul_sum]
    exact sum_eq_zero fun i _ => (he i).2.1
  apply (h.resolvent hS ha ha₁ hb hb₁ hw h₁ h₂).trans
  rw [show Quantum.channel G (∑ i ∈ range m, Q i) = ∑ i ∈ range m, Q (i+1) by
      rw [map_sum]; exact sum_congr rfl fun i _ => (Function.iterate_succ_apply' _ _ _).symm,
    ← Finset.sum_sub_distrib, Finset.sum_range_sub', show Q 0 = D by rfl]
  apply (mul_le_mul_of_nonneg_left
    ((hs_sub D _).trans (add_le_add_right (he m).2.2 _)) (by positivity)).trans_eq
  ring

end Kpz.ModeExclusion.Quantum
