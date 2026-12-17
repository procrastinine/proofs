import Kpz.Yangian.PolynomialGate

/-!
# The rational Yang--Baxter identity

Clear each denominator separately. The resulting equality of
polynomial matrices holds first on the real plane and then on the
complex plane, one rapidity difference at a time. In this form the
identity also makes sense at the zeros of the chosen denominators.
-/

noncomputable section

open Matrix Kpz.LaxFamily

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
  {A : Rep G ι} {B : Rep G κ} {C : Rep G ρ}
  {L : ℝ → PairM ι κ} {R : ℝ → PairM ι ρ} {T : ℝ → PairM κ ρ}

theorem LiftGate.intertwine (l : LiftGate L) (hl : ∀ u, GateAt A B u (L u))
    (a : Fin N) (u : ℂ) :
    l.num u * (u • pairY A B a - (Complex.I / 2) • adM (pairX A B) (pairY A B a)) =
      (u • pairY A B a + (Complex.I / 2) • adM (pairX A B) (pairY A B a)) * l.num u := by
  have hp := (PolyMatrix.const (pairY A B a)).smul PolyScalar.id
  have hq := PolyMatrix.const ((Complex.I / 2) • adM (pairX A B) (pairY A B a))
  apply (l.poly.mul (hp.sub hq)).axis ((hp.add hq).mul l.poly) _ u
  intro x
  rw [l.clears, smul_mul_assoc, mul_smul_comm, (hl x).intertwine]

lemma braid_smul {X : PairM ι κ} {Y : PairM ι ρ} {Z : PairM κ ρ}
    (he : braidDiff X Y Z = 0) (a b c : ℂ) :
    braidDiff (a • X) (b • Y) (c • Z) = 0 := by
  rw [braidDiff, sub_eq_zero] at he
  simp only [braidDiff, emb12_smul, emb13_smul, emb23_smul, smul_mul_smul_comm, he,
    mul_comm, mul_left_comm, mul_assoc, sub_self]

lemma PolyMatrix.braid {X : ℂ → PairM ι κ} {Y : ℂ → PairM ι ρ} {Z : ℂ → PairM κ ρ}
    (hx : PolyMatrix X) (hy : PolyMatrix Y) (hz : PolyMatrix Z) :
    PolyMatrix (fun z => braidDiff (X z) (Y z) (Z z)) := by
  have h₁ := hx.map (emb12Hom ι κ ρ).toLinearMap
  have h₂ := hy.map (emb13Hom ι κ ρ).toLinearMap
  have h₃ := hz.map (emb23Hom ι κ ρ).toLinearMap
  exact ((h₁.mul h₂).mul h₃).sub ((h₃.mul h₂).mul h₁)

namespace LiftGate

variable (l : LiftGate L) (r : LiftGate R) (t : LiftGate T)
    (he : ∀ x y : ℝ, braidDiff (L x) (R (x+y)) (T y) = 0)

include he

theorem numerator (x y : ℂ) :
    braidDiff (l.num x) (r.num (x+y)) (t.num y) = 0 := by
  have h₀ (a b : ℝ) : braidDiff (l.num a) (r.num (a+b : ℂ)) (t.num b) = 0 := by
    rw [← Complex.ofReal_add, l.clears, r.clears, t.clears]
    exact braid_smul (he a b) _ _ _
  have h₁ (b : ℝ) : braidDiff (l.num x) (r.num (x+b)) (t.num b) = 0 :=
    (l.poly.braid (r.poly.comp (PolyScalar.id.add (PolyScalar.const b)))
      (PolyMatrix.const (t.num b))).axis (PolyMatrix.const 0) (fun a => h₀ a b) x
  exact ((PolyMatrix.const (l.num x)).braid
    (r.poly.comp ((PolyScalar.const x).add PolyScalar.id)) t.poly).axis
      (PolyMatrix.const 0) h₁ y

theorem braid (u v w : ℂ) :
    emb12 (l.value (u-v)) * emb13 (r.value (u-w)) * emb23 (t.value (v-w)) =
    emb23 (t.value (v-w)) * emb13 (r.value (u-w)) * emb12 (l.value (u-v)) := by
  have hh := numerator l r t he (u-v) (v-w)
  rw [sub_add_sub_cancel] at hh
  exact sub_eq_zero.mp (braid_smul hh _ _ _)

end LiftGate

lemma LiftGate.continuous {α : Type*} {M : ℝ → Matrix α α ℂ}
    (m : LiftGate M) : Continuous M := by
  apply continuous_matrix
  intro i j
  have hr : RealAxisRational (fun u => M u i j) := by
    obtain ⟨P,hP⟩ := m.poly i j
    refine ⟨P,m.denom,m.safe,fun u => ?_⟩
    dsimp only at hP ⊢
    rw [← hP, m.clears, Matrix.smul_apply, smul_eq_mul, mul_comm,
      mul_div_cancel_right₀ _ (m.safe u)]
  exact hr.continuous

namespace PairSpectrum

variable [Nonempty ι] [Nonempty κ] [Nonempty ρ]
  {J K H : Type*} [Fintype J] [Fintype K] [Fintype H]
  {S : PairSpectrum A B J} {U : PairSpectrum A C K} {W : PairSpectrum B C H}
  {p : ℝ → J → ℂ} {q : ℝ → K → ℂ} {s : ℝ → H → ℂ}

/-- Rational Yang--Baxter for arbitrary consistent labellings. The
chosen common denominators may be different in the three pairs. -/
theorem rational_yang_baxter
    (l : LiftGate (fun x => S.op (p x))) (r : LiftGate (fun x => U.op (q x)))
    (t : LiftGate (fun x => W.op (s x)))
    (hp : ∀ x, S.Ratio x (p x)) (hq : ∀ x, U.Ratio x (q x)) (hs : ∀ x, W.Ratio x (s x))
    (u v w : ℂ) :
    emb12 (l.value (u-v)) * emb13 (r.value (u-w)) * emb23 (t.value (v-w)) =
    emb23 (t.value (v-w)) * emb13 (r.value (u-w)) * emb12 (l.value (u-v)) := by
  apply LiftGate.braid l r t _ u v w
  intro x y
  have he := Kpz.Yangian.yang_baxter l.continuous r.continuous t.continuous
    (fun x => S.gate_iff.mpr (hp x)) (fun x => U.gate_iff.mpr (hq x))
    (fun x => W.gate_iff.mpr (hs x)) (x+y) y 0
  rw [add_sub_cancel_right, sub_zero, sub_zero] at he
  exact sub_eq_zero.mpr he

theorem forest_complex
    (S : PairSpectrum A B J) (U : PairSpectrum A C K) (W : PairSpectrum B C H)
    (hs : S.graph.IsAcyclic) (hu : U.graph.IsAcyclic) (hw : W.graph.IsAcyclic)
    (gs : S.Gaps) (gu : U.Gaps) (gw : W.Gaps) (j₀ : J) (k₀ : K) (i₀ : H) :
    ∃ (f : ℝ → J → ℂ) (g : ℝ → K → ℂ) (b : ℝ → H → ℂ),
      S.Labels j₀ f ∧ U.Labels k₀ g ∧ W.Labels i₀ b ∧
      ∃ (l : LiftGate (fun x => S.op (f x))) (r : LiftGate (fun x => U.op (g x)))
        (t : LiftGate (fun x => W.op (b x))),
      ∀ u v w : ℂ,
        emb12 (l.value (u-v)) * emb13 (r.value (u-w)) * emb23 (t.value (v-w)) =
        emb23 (t.value (v-w)) * emb13 (r.value (u-w)) * emb12 (l.value (u-v)) := by
  obtain ⟨f,hf⟩ := S.forest hs gs j₀
  obtain ⟨g,hg⟩ := U.forest hu gu k₀
  obtain ⟨b,hb⟩ := W.forest hw gw i₀
  obtain ⟨l⟩ := S.lift_exists hf.rational
  obtain ⟨r⟩ := U.lift_exists hg.rational
  obtain ⟨t⟩ := W.lift_exists hb.rational
  exact ⟨f,g,b,hf,hg,hb,l,r,t,rational_yang_baxter l r t hf.ratios hg.ratios hb.ratios⟩

end PairSpectrum

end Kpz.Yangian
