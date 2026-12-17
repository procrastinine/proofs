import Kpz.ModeExclusion.PulseResolvent
import Kpz.Profile.WaveContactEquation
import Kpz.Profile.ScatterCollision

/-!
# A differentiated exchange without choosing a differentiable phase

The two linear equations for a centred logarithmic derivative suffice for
the scalar cut. Take any cluster point of the unitary exchanges as the first
rapidity tends to zero. Difference quotients solve equations with convergent
right sides, so a solution at the limit follows from closedness of the
range of a finite-dimensional linear map. The scalar part is then removed.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid

namespace Kpz.ModeExclusion.Quantum

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {X Y : Mat ι} {r b v : ℝ}

open Filter Topology Kpz.Profile.Cut.Contact
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {u : ℝ} {U W : Mat ι}

omit [Nonempty ι] in
private lemma exchange_shift (h : Exchange X Y U u v) :
    U * (X * phase Y v + (Complex.I * (u:ℂ)) • X) =
      (phase Y v * X + (Complex.I * (u:ℂ)) • X) * U := by
  rw [phase, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  simpa only [Complex.ofReal_sub, mul_sub, sub_smul, sub_add_eq_add_sub,
    ← add_sub_assoc] using h.remaining

omit [Nonempty ι] in
lemma exchange_zero (h : Exchange X Y U 0 v) :
    U * (X * phase Y v) = (phase Y v * X) * U := by
  simpa using exchange_shift h

omit [Nonempty ι] in
private lemma dual_relation {S T : Mat ι} (hu : Uᴴ * U = 1) (h : U * S = T * U) :
    Uᴴ * T = S * Uᴴ := by
  calc
    Uᴴ * T = Uᴴ * T * (U * Uᴴ) := by rw [mul_eq_one_comm.mp hu, Matrix.mul_one]
    _ = S * Uᴴ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ T, ← h,
      ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]

omit [Nonempty ι] in
lemma difference_equation (hu : Uᴴ * U = 1)
    (h : Exchange X Y U 0 v) (g : Exchange X Y W u v) (h₀ : u ≠ 0) :
    let D := (Complex.I / (u:ℂ)) • (Uᴴ * W)
    Commute D (X+Y) ∧
      D * (X * phase Y v) - (X * phase Y v) * D = Uᴴ * W * X - Uᴴ * X * W := by
  have hp : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
  have hc : Commute Uᴴ (X+Y) := dual_relation hu h.total
  have hd : Commute W (X+Y) := g.total
  refine ⟨(hc.mul_left hd).smul_left _, ?_⟩
  have he := congrArg (Uᴴ * ·) (exchange_shift g)
  rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add Uᴴ, ← Matrix.mul_assoc Uᴴ, dual_relation hu (exchange_zero h),
    Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc Uᴴ X] at he
  rw [← Matrix.mul_assoc Uᴴ W, Matrix.mul_assoc (X * phase Y v)] at he
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  rw [show Uᴴ * W * (X * phase Y v) - X * phase Y v * (Uᴴ * W) =
        (Complex.I * u) • (Uᴴ * X * W - Uᴴ * W * X) by
      rw [smul_sub,sub_eq_sub_iff_add_eq_add,he,add_comm],
    smul_smul, show Complex.I / (u:ℂ) * (Complex.I * u) = -1 by
      field_simp; simp, neg_one_smul, neg_sub]

/-- The differential equation at zero rapidity and the exchange that
relates the two register orders are selected together. -/
structure Tangent (X Y : Mat ι) (v : ℝ) (U D : Mat ι) : Prop where
  exchange : Exchange X Y U 0 v
  unit : Uᴴ*U = 1
  total : Commute D (X+Y)
  deriv : D * (X * phase Y v) - (X * phase Y v) * D = X - Uᴴ*X*U

omit [Nonempty ι] in
lemma Tangent.driven {D : Mat ι} (h : Tangent X Y v U D) (hx : Radius X r) :
    Driven X Y D v := by
  unfold Driven
  rw [Matrix.mul_assoc, ← hx.factor_gap h.total, h.deriv, Matrix.mul_sub]
  have he := h.exchange.shifted h.unit hx.square
  rw [zero_sub, Complex.ofReal_neg, mul_neg, neg_smul, neg_smul] at he
  unfold phase
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [←sub_eq_add_neg,←sub_eq_add_neg] at he
  rw [he,Matrix.add_mul,Matrix.mul_add]
  abel

private def equations (X Y : Mat ι) (v : ℝ) (F : Mat κ →ₐ[ℂ] Mat ι) :
    Mat κ →ₗ[ℂ] Mat ι × Mat ι where
  toFun D := (F D * (X+Y) - (X+Y) * F D, F D * (X * phase Y v) - (X * phase Y v) * F D)
  map_add' A B := by
    ext1 <;> simp only [map_add, Matrix.add_mul, Matrix.mul_add, Prod.fst_add, Prod.snd_add] <;> abel
  map_smul' c A := by
    ext1 <;> simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, Prod.smul_fst,
      Prod.smul_snd, RingHom.id_apply, smul_sub]

omit [Nonempty ι] in
private lemma exchange_limit {u : ℕ → ℝ} {W : ℕ → Mat ι}
    (hu : Tendsto u atTop (𝓝 0)) (hw : Tendsto W atTop (𝓝 U))
    (h : ∀ n, Exchange X Y (W n) (u n) v) : Exchange X Y U 0 v := by
  intro z
  have hf : Continuous fun w => factor X w z := by unfold factor; fun_prop
  have hf' := (hf.tendsto _).comp hu
  refine tendsto_nhds_unique (hw.mul (hf'.mul_const (factor Y v z))) ?_
  exact (((hf'.const_mul (factor Y v z)).mul hw).congr' (.of_forall fun n => (h n z).symm))

omit [Nonempty ι] in
/-- Existence of the differential exchange using the exchange identities
and compactness of the unitaries. No choice of phase along the rapidity line
is required. -/
theorem tangent_exists (F : Mat κ →ₐ[ℂ] Mat ι)
    (hF : ∀ A, F Aᴴ = (F A)ᴴ)
    (h : ∀ u, ∃ E : unitaryGroup κ ℂ, Exchange X Y (F E.val) u v) :
    ∃ (E : unitaryGroup κ ℂ) (D : Mat κ), tauA D = 0 ∧ Tangent X Y v (F E.val) (F D) := by
  let _ : CompactSpace (unitaryGroup κ ℂ) := compact_unitary
  let u (n : ℕ) := (1:ℝ)/(n+1)
  choose A hA using fun n : ℕ => h (u n)
  obtain ⟨E, φ, hp, ht⟩ := CompactSpace.tendsto_subseq A
  let B := F E.val
  let W (i : ℕ) := F (A (φ i)).val
  have hb : Bᴴ*B = 1 := by
    rw [show B = F E.val by rfl, ← hF, ← map_mul, show E.valᴴ * E.val = 1 from E.property.1,
      map_one]
  have hw : Tendsto W atTop (𝓝 B) :=
    (F.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
      ((continuous_subtype_val.tendsto _).comp ht)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Exchange X Y B 0 v :=
    exchange_limit (hu.comp hp.tendsto_atTop) hw (fun i => hA (φ i))
  have hc := (equations X Y v F).range.isClosed_of_finiteDimensional
  have hm : (0, X - Bᴴ*X*B) ∈ (equations X Y v F).range := by
    have hlim := (((hw.const_mul Bᴴ).mul_const X).sub (hw.const_mul (Bᴴ*X)))
    rw [hb, Matrix.one_mul] at hlim
    refine hc.mem_of_tendsto ((tendsto_const_nhds (x := (0:Mat ι))).prodMk_nhds hlim)
      (.of_forall fun i => ?_)
    refine ⟨(Complex.I / (u (φ i):ℂ)) • (E.valᴴ * (A (φ i)).val), ?_⟩
    have hne : u (φ i) ≠ 0 := by unfold u; positivity
    obtain ⟨hs, hd⟩ := difference_equation hb he (hA (φ i)) hne
    dsimp only [equations, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_smul, map_mul, hF]
    exact Prod.ext (sub_eq_zero.mpr hs.eq) hd
  obtain ⟨D,hd⟩ := hm
  have h₁ : Commute (F D) (X+Y) := sub_eq_zero.mp (congrArg Prod.fst hd)
  have h₂ : F D * (X * phase Y v) - (X * phase Y v) * F D = X - Bᴴ*X*B :=
    congrArg Prod.snd hd
  refine ⟨E,D - tauA D • 1, ?_, he,hb, ?_, ?_⟩
  · rw [tauA_sub, tauA_smul, tauA_one, mul_one, sub_self]
  · rw [map_sub,map_smul,map_one]
    exact h₁.sub_left ((Commute.one_left _).smul_left _)
  · rw [map_sub,map_smul,map_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,sub_sub_sub_cancel_right]
    exact h₂

end Kpz.ModeExclusion.Quantum
