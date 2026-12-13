import Kpz.Profile.ScatterShiftedPair

/-!
# The normalized exchange at complex shifts

When the first monodromy coefficient is invertible at two conjugate
shifts, the normalized exchange exists, is unique, and passes to its
adjoint under conjugation of the parameter. It sends the difference
of the two generators to a rational multiple of itself.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [LinearOrder d] [Nonempty d] [Nonempty ι]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {ξ : ι → ℂ} {b : d → ℝ} {r t : ℂ}
  {V W : Matrix ι ι ℂ}

structure ShiftExchange (X Y : Matrix d d (Matrix ι ι ℂ)) (ξ : ι → ℂ)
    (t : ℂ) (V : Matrix ι ι ℂ) : Prop where
  highest : V *ᵥ ξ = ξ
  total : Intertwines V (X + Y) (X + Y)
  constant : Intertwines V ((X + t • 1) * Y) (X * (Y + t • 1))

lemma Realizes.exchange (h : Realizes V (shiftGraph X Y ξ t))
    (hd : FullDomain (shiftGraph X Y ξ t)) : ShiftExchange X Y ξ t V :=
  ⟨h _ (Pencil.paired_vector _ _ _ _),
    fun i j => related_intertwines hd h (shiftGraph_S X Y ξ t i j),
    fun i j => related_intertwines hd h (shiftGraph_C X Y ξ t i j)⟩

lemma ShiftExchange.realizes (h : ShiftExchange X Y ξ t V) :
    Realizes V (shiftGraph X Y ξ t) := by
  refine Realizes.paired (P := frontPencil X Y t) (Q := backPencil X Y t) h.highest ?_ h.constant
  change Intertwines V (X + t • 1 + Y) (X + (Y + t • 1))
  rw [add_right_comm X, ← add_assoc]
  exact h.total.add ((Intertwines.one V).smul t)

lemma ShiftExchange.unique (h : ShiftExchange X Y ξ t V) (g : ShiftExchange X Y ξ t W)
    (hyy : Y * Y = r • 1) (hcyc : JointCyclic X Y ξ)
    (hu : IsUnit (X + Y + t • 1)) : V = W :=
  h.realizes.unique g.realizes (shift_full hyy hcyc hu)

theorem strip_exchange (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (hxx : X * X = r • 1) (hyy : Y * Y = r • 1)
    (hl : Brackets X X) (hr : Brackets Y Y) (hc : Independent X Y)
    (hξ : star ξ ⬝ᵥ ξ = 1)
    (ha : Extremal X ξ (fun i => (b i : ℂ))) (hb : Extremal Y ξ (fun i => (b i : ℂ)))
    (hcyc : JointCyclic X Y ξ)
    (hu : IsUnit (X + Y + t • 1)) (hu' : IsUnit (X + Y + star t • 1)) :
    ∃ V, ShiftExchange X Y ξ t V ∧ ShiftExchange X Y ξ (star t) Vᴴ := by
  have hg : MixedGram (shiftGraph X Y ξ t) (shiftGraph X Y ξ (star t)) :=
    mixed_gram (shift_weight_moments hx hy hl hr hc hξ ha hb (star t))
      (shift_adjoint hx hy hxx hyy t ξ)
  have hd := shift_full hyy hcyc hu
  have hd' := shift_full hyy hcyc hu'
  obtain ⟨V, hv, hv'⟩ := mixed_graph hg hd hd'
  exact ⟨V, hv.exchange hd, hv'.exchange hd'⟩

lemma Intertwines.trans {A B C : Matrix d d (Matrix ι ι ℂ)}
    (h : Intertwines V B C) (g : Intertwines W A B) : Intertwines (V * W) A C := by
  intro i j
  rw [Matrix.mul_assoc, g, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma Intertwines.product {A B C D : Matrix d d (Matrix ι ι ℂ)}
    (h : Intertwines V A B) (g : Intertwines V C D) : Intertwines V (A * C) (B * D) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, g, Matrix.mul_assoc]

lemma ShiftExchange.reverse (h : ShiftExchange X Y ξ (-t) V) :
    Intertwines V (X * (Y + t • 1)) ((X + t • 1) * Y) := by
  have he := h.constant.add (h.total.smul t)
  convert he using 1 <;>
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, smul_add, neg_smul, Matrix.neg_mul, Matrix.mul_neg] <;> abel

lemma ShiftExchange.inv_mul (h : ShiftExchange X Y ξ (-t) V) (g : ShiftExchange X Y ξ t W)
    (hyy : Y * Y = r • 1) (hcyc : JointCyclic X Y ξ)
    (hu : IsUnit (X + Y + t • 1)) : V * W = 1 := by
  have h₀ : FullDomain ((frontPencil X Y t).paired (frontPencil X Y t) ξ ξ) := by
    intro v
    obtain ⟨w, hw⟩ := shift_full hyy hcyc hu v
    have hm : (v, v) ∈ (frontPencil X Y t).paired (frontPencil X Y t) ξ ξ := by
      suffices ∀ p ∈ shiftGraph X Y ξ t, (p.1, p.1) ∈
          (frontPencil X Y t).paired (frontPencil X Y t) ξ ξ from this _ hw
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨w, rfl⟩ := hp
        exact Pencil.paired_word _ _ _ _ w
      | zero => exact Submodule.zero_mem _
      | add p q _ _ hp hq => exact Submodule.add_mem _ hp hq
      | smul c p _ hp => exact Submodule.smul_mem _ c hp
    exact ⟨_, hm⟩
  have he : Intertwines (V * W) (frontPencil X Y t).S (frontPencil X Y t).S := by
    change Intertwines _ (X + t • 1 + Y) (X + t • 1 + Y)
    rw [add_right_comm X]
    exact (h.total.trans g.total).add ((Intertwines.one _).smul _)
  apply Realizes.unique (R := (frontPencil X Y t).paired (frontPencil X Y t) ξ ξ)
    (Realizes.paired _ he (h.reverse.trans g.constant)) _ h₀
  · rw [← mulVec_mulVec, g.highest, h.highest]
  apply Realizes.paired (one_mulVec _)
  · intro i j
    rw [Matrix.one_mul, Matrix.mul_one]
  intro i j
  rw [Matrix.one_mul, Matrix.mul_one]

lemma ShiftExchange.difference (h : ShiftExchange X Y ξ t V) (hxx : X * X = r • 1)
    (hyy : Y * Y = r • 1) :
    Intertwines V ((X + Y + t • 1) * (X - Y)) ((X + Y - t • 1) * (X - Y)) := by
  have he := ((h.total.product h.total).add (h.total.smul t)).sub (h.constant.add h.constant)
  have hf := he.sub ((Intertwines.one V).smul (r + r))
  convert hf using 1 <;>
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_add, add_smul, hxx, hyy] <;> abel

end Kpz.Profile.Scatter
