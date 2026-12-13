import Kpz.Profile.LimitDiagonal
import Kpz.Profile.LimitSigns

/-!
# Spectral marks on the signed lists

Each active mark acts by one real rectangular row or its adjoint.
Inactive marks have multiplier one. The signed lists then satisfy the
three normalized cut identities needed by the finite scattering theorem.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory

namespace Kpz.Profile.Cut

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Scatter Kpz.LaxFamily

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {D : ChargeSpectrum q κ} {N : ℝ} {F : ℝ × Ω → X → ℂ}
  {A P : Set X} {a : X → ℕ} {l : X → RowLabel}

open Classical in
def markMultiplier (P : Set X) (F : ℝ × Ω → X → ℂ) (x : X) (p : ℝ × Ω) :=
  if x ∈ P then F p x else conj (F p x)

/-- Information about a single mark, including its action on the
common spectral space. All labels have a valid auxiliary register. -/
structure Marks (hS : IsDefiningSU S) (D : ChargeSpectrum q κ)
    (a : X → ℕ) (l : X → RowLabel) (N : ℝ)
    (A P : Set X) (F : ℝ × Ω → X → ℂ) : Prop where
  upper : ∀ x, a x ≤ d
  lower : ∀ x, 1 ≤ a x
  sign : MeasurableSet P
  width_le : ∀ x ∈ A, (width N (l x) : ℝ) ≤ N
  active : ∀ x ∈ A, Diagonal D
    ((exteriorRectangle (upper x) (width N (l x))).realGate S hS (upper x) (lower x)
      (N * (l x).v)).Trow (markMultiplier P F x)
  inactive : ∀ x ∉ A, ∀ᵐ p ∂brillouin ⊗ₘ κ, F p x = 1

namespace Marks

variable (h : Marks hS D a l N A P F) {s : Sample X}

include h

theorem identities (hh : q.IsHermitian) (ht : trace q = 0) (hN : 0 < N) :
    let ha : ∀ i, sampleMarks a s i ≤ d := fun i => h.upper (s.2 i.val)
    let L := positiveList A P s
    let M := negativeList A P s
    let r := sampleMarks l s
    CutIdentities N κ F s (blockUnitary (exteriorGates ha r N) L M)
      ((N:ℂ)⁻¹ • exteriorCharge ha r N q L) ((N:ℂ)⁻¹ • exteriorCharge ha r N q M) := by
  let ha : ∀ i, sampleMarks a s i ≤ d := fun i => h.upper (s.2 i.val)
  let ha₁ : ∀ i, 1 ≤ sampleMarks a s i := fun i => h.lower (s.2 i.val)
  have hact : ∀ᵐ p ∂brillouin ⊗ₘ κ, ∀ i : Fin s.1, s.2 i.val ∉ A → F p (s.2 i.val) = 1 := by
    refine ae_all_iff.mpr (fun i => ?_)
    by_cases ha : s.2 i.val ∈ A
    · exact .of_forall fun _ he => (he ha).elim
    filter_upwards [h.inactive (s.2 i.val) ha] with p hp _
    exact hp
  apply cut_identities (D := D) S hS ha ha₁ (sampleMarks l s)
    hh ht hN (signedLists_nodup A P s) h.sign
  · apply positive_diagonal hact
    intro i ha hp
    have e := h.active _ ha
    rw [show markMultiplier P F (s.2 i.val) = (fun p => F p (s.2 i.val)) by
      ext p; simp [markMultiplier,hp]] at e
    exact e
  · apply negative_diagonal hact
    intro i ha hp
    have e := h.active _ ha
    rw [show markMultiplier P F (s.2 i.val) = (fun p => conj (F p (s.2 i.val))) by
      ext p; simp [markMultiplier,hp]] at e
    exact e

lemma active_cost (hh : q.IsHermitian) (ht : trace q = 0) {x : X} (hx : x ∈ A) :
    let R := exteriorRectangle (h.upper x) (width N (l x))
    Integrable (markCost F x) (brillouin ⊗ₘ κ) ∧
      (∫ p, markCost F x p ∂brillouin ⊗ₘ κ) =
        (tauA (R.action q * R.action q)).re / 2 := by
  let R := exteriorRectangle (h.upper x) (width N (l x))
  let u := N * (l x).v
  let f := markMultiplier P F x
  have hf := h.active _ hx
  have hb := rectangle_boundary S hS R (h.upper x) (h.lower x) u hh ht
    (AlgHom.id ℂ _) (fun _ => rfl)
  have he : markCost F x = (fun p => (conj (1-f p) * (1-f p)).re / Dk p.1^2 / 2) := by
    funext p
    have hn : ‖1-f p‖ = ‖1-F p x‖ := by
      by_cases hp : x ∈ P
      · simp [f,markMultiplier,hp]
      simp only [f,markMultiplier,ite_eq_right hp]
      rw [show 1 - conj (F p x) = conj (1-F p x) by rw [map_sub,map_one],Complex.norm_conj]
    rw [mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hn]
    unfold markCost
    ring
  rw [he]
  refine ⟨(hb.overlap_integrable hf hb hf).div_const 2,?_⟩
  have heq := hb.overlap hf hb hf 1
  rw [hb.self,cutOverlap,one_pow,div_one,div_one] at heq
  rw [integral_div,heq]
  rfl

lemma inactive_cost {x : X} (hx : x ∉ A) :
    markCost F x =ᵐ[brillouin ⊗ₘ κ] (fun _ => 0) := by
  filter_upwards [h.inactive _ hx] with p hp
  simp [markCost,hp]

theorem rowBound [IsMarkovKernel κ] (hh : q.IsHermitian) (ht : trace q = 0)
    (hN : 1 ≤ N) {C : ℝ} (hc : (d:ℝ) / 4 ≤ C)
    (hm : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1) :
    RowBound N C κ F := by
  refine ⟨hm,hu,?_,?_⟩
  · intro x
    by_cases hx : x ∈ A
    · exact (h.active_cost hh ht hx).1
    exact (integrable_zero _ _ _).congr (h.inactive_cost hx).symm
  intro x
  by_cases hx : x ∈ A
  · rw [(h.active_cost hh ht hx).2]
    have he := (exteriorRectangle (h.upper x) (width N (l x))).action_variance_le
      (h.upper x) S.two_le ht (D.trace_square hh) (h.width_le _ hx) hN
    linarith only [he,mul_le_mul_of_nonneg_right hc (sq_nonneg N)]
  rw [integral_congr_ae (h.inactive_cost hx),integral_zero]
  exact mul_nonneg (le_trans (by positivity) hc) (sq_nonneg _)

end Marks

end Kpz.Profile.Cut
