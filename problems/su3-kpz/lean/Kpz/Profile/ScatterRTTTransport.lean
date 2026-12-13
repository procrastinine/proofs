import Kpz.Profile.ScatterRTTCovariance

/-!
# The RTT relations under similarity and limits

Two operations will be used to produce the limiting RTT relations.
An invertible common intertwiner transports them from one pair of
coefficients to another, and the relations are closed under passage
to a pointwise limit.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Filter Topology

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  {V : Matrix ι ι ℂ} {S C S' C' : Matrix d d (Matrix ι ι ℂ)}

private lemma transport_mul {A A' B B' : Matrix ι ι ℂ} (hA : V*A = A'*V)
    (hB : V*B = B'*V) : V * (A*B) = A'*B'*V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]

lemma Intertwines.brackets (hS : Intertwines V S S') (hC : Intertwines V C C')
    (hu : IsUnit V) (h : Brackets S C) : Brackets S' C' := by
  intro i j k l
  apply hu.mul_right_cancel
  calc
    _ = V * (S i j * C k l - C k l * S i j) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, transport_mul (hS i j) (hC k l),
        transport_mul (hC k l) (hS i j)]
    _ = _ := by
      rw [h, Matrix.mul_sub, Matrix.sub_mul]
      unfold Intertwines at hC
      split_ifs <;> simp only [hC, Matrix.zero_mul, Matrix.mul_zero]

theorem RTT.transport (h : RTT S C) (hu : IsUnit V) (hS : Intertwines V S S')
    (hC : Intertwines V C C') : RTT S' C' := by
  refine ⟨hS.brackets hS hu h.linear, hS.brackets hC hu h.mixed, ?_⟩
  intro i j k l
  apply hu.mul_right_cancel
  calc
    _ = V * (C i j * C k l - C k l * C i j) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, transport_mul (hC i j) (hC k l),
        transport_mul (hC k l) (hC i j)]
    _ = _ := by
      rw [h.constant]
      rw [Matrix.sub_mul, Matrix.mul_sub, transport_mul (hC k j) (hS i l),
        transport_mul (hS k j) (hC i l)]

theorem RTT.pointwise_limit {α : Type*} {l : Filter α} [l.NeBot]
    {M : α → Matrix d d (Matrix ι ι ℂ)}
    (h : ∀ᶠ x in l, RTT S (M x))
    (hc : ∀ i j, Tendsto (fun x => M x i j) l (𝓝 (C i j))) : RTT S C := by
  refine ⟨h.exists.choose_spec.linear, ?_, ?_⟩
  · intro i j k m
    have he : ∀ᶠ x in l, S i j * M x k m - M x k m * S i j =
        (if i = m then M x k j else 0) - (if k = j then M x i m else 0) :=
      h.mono fun _ hx => hx.mixed i j k m
    have h₁ : Tendsto (fun x => if i = m then M x k j else 0)
        l (𝓝 (if i = m then C k j else 0)) := by
      by_cases hi : i = m
      · simpa only [hi, ite_true] using hc k j
      simpa only [ite_eq_right hi] using
        (tendsto_const_nhds (f := l) (x := (0 : Matrix ι ι ℂ)))
    have h₂ : Tendsto (fun x => if k = j then M x i m else 0)
        l (𝓝 (if k = j then C i m else 0)) := by
      by_cases hk : k = j
      · simpa only [hk, ite_true] using hc i m
      simpa only [ite_eq_right hk] using
        (tendsto_const_nhds (f := l) (x := (0 : Matrix ι ι ℂ)))
    exact tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_const_nhds.mul (hc k m)).sub ((hc k m).mul tendsto_const_nhds))
      (h₁.sub h₂) he
  intro i j k m
  exact tendsto_nhds_unique_of_eventuallyEq
    (((hc i j).mul (hc k m)).sub ((hc k m).mul (hc i j)))
    (((hc k j).mul tendsto_const_nhds).sub (tendsto_const_nhds.mul (hc i m)))
    (h.mono fun _ hx => hx.constant i j k m)

end Kpz.Profile.Scatter
