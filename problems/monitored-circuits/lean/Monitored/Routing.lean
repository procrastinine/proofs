module

public import Monitored.Network

/-!
# A maximal minor from disjoint routes

The colours of any nonzero summand in the constructed minor must
agree at the terminals. To prove this, retain only the wires carrying
one given colour in the integral flow for one route. This works even
if a route happens to contain a cycle. The diagonal is a positive
integer because it counts colourings and we exhibit at least one.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored

section

variable {I J K : Type*}

theorem card_le_of_minor [Fintype J] [Fintype K] [DecidableEq K]
    (M : Matrix I J ℂ) {r : K → I} {c : K → J} (h : (M.submatrix r c).det ≠ 0) :
    Fintype.card K ≤ M.rank := by
  rw [← Matrix.rank_of_isUnit _ ((M.submatrix r c).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr h))]
  exact Matrix.rank_submatrix_le _ _ _

theorem det_diagonal_block [Fintype K] [DecidableEq K] (M : Matrix K K ℂ)
    (hd : ∀ i, M i i ≠ 0) (ho : ∀ i j, i ≠ j → M i j = 0) : M.det ≠ 0 := by
  have heq : M = Matrix.diagonal fun i => M i i := by
    ext i j
    by_cases h : i = j
    · simp [h]
    · exact (ho i j h).trans (Matrix.diagonal_apply_ne _ h).symm
  rw [heq, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

end

namespace Wiring.Routing

variable {V E D : Type*} [DecidableEq V] [Fintype E] {G : Wiring V E}
  {k : ℕ} (p : G.Routing k) (d : D)

def paint (x : Fin k → D) (e : E) : D := by
  classical
  exact if h : ∃ i, p.flow i e ≠ 0 then x h.choose else d

theorem paint_on (x : Fin k → D) {i : Fin k} {e : E} (he : p.flow i e ≠ 0) :
    p.paint d x e = x i := by
  have h : ∃ i, p.flow i e ≠ 0 := ⟨i, he⟩
  unfold paint
  rw [dite_eq_left h, p.disjoint _ i e h.choose_spec he]

def label (v : V) (x : Fin k → D) : G.Leg D v := G.view v (p.paint d x)

/-- Accept precisely the local patterns made by the routes at a gate. -/
def Accept (v : V) (y : G.Leg D v) : Prop :=
  v = G.input ∨ v = G.output ∨ ∃ x, p.label d v x = y

def witness : G.Tensor D := by
  classical
  exact fun v y => if p.Accept d v y then 1 else 0

theorem witness_terminal {v : V} (hv : v = G.input ∨ v = G.output) (y : G.Leg D v) :
    p.witness d v y = 1 := by
  unfold witness
  exact ite_eq_left (hv.imp_right Or.inl)

variable [DecidableEq D]

theorem masked_div (s : E → D) (v : V) (x : Fin k → D) (h : p.label d v x = G.view v s)
    (i : Fin k) (c : D) :
    G.div (fun e => if s e = c then p.flow i e else 0) v =
      if x i = c then G.charge G.output v else 0 := by
  rw [← one_mul (G.charge G.output v), ← p.sends i v]
  unfold div
  suffices H : (∑ e, (if s e = c then p.flow i e else 0) * G.coeff v e) =
      ∑ e, if x i = c then p.flow i e * G.coeff v e else 0 by
    simpa [sum_ite_irrel] using H
  refine sum_congr rfl fun e _ => ?_
  by_cases he : p.flow i e = 0
  · simp [he]
  by_cases hv : G.a e = v ∨ G.b e = v
  · have hs : p.paint d x e = s e := congrFun h ⟨e, hv⟩
    rw [← hs, p.paint_on d x he, ite_mul, zero_mul]
  · simp [coeff, (not_or.mp hv).1, (not_or.mp hv).2]

variable [Fintype V]

theorem agree {s : E → D} {x y : Fin k → D}
    (hx : G.view G.output s = p.label d G.output x)
    (hy : G.view G.input s = p.label d G.input y)
    (hs : ∀ v, p.Accept d v (G.view v s)) : x = y := by
  funext i
  let f (e : E) : ℤ := if s e = y i then p.flow i e else 0
  have hdiv (v : V) :
      G.div f v = (if G.input = v then 1 else 0) -
        (if G.output = v then (if x i = y i then 1 else 0) else 0) := by
    by_cases h : G.input = v
    · subst v
      rw [show G.div f G.input = _ from p.masked_div d s _ y hy.symm i (y i)]
      simp [charge, Ne.symm G.distinct]
    by_cases h' : G.output = v
    · subst v
      rw [show G.div f G.output = _ from p.masked_div d s _ x hx.symm i (y i)]
      by_cases he : x i = y i <;> simp [charge, G.distinct, he]
    obtain ⟨z, hz⟩ :=
      ((hs v).resolve_left (Ne.symm h)).resolve_left (Ne.symm h')
    rw [show G.div f v = _ from p.masked_div d s _ z hz i (y i)]
    simp [charge, h, h']
  have h : (∑ v, G.div f v) = 0 := by simp [G.sum_div]
  by_contra hn
  simp [hdiv, hn] at h

variable [DecidableEq E] [Fintype D]

def minor (T : G.Tensor D) : Matrix (Fin k → D) (Fin k → D) ℂ :=
  (G.transfer T).submatrix (p.label d G.output) (p.label d G.input)

def Compatible (x y : Fin k → D) (s : E → D) : Prop :=
  (G.view G.output s = p.label d G.output x ∧ G.view G.input s = p.label d G.input y) ∧
    ∀ v, p.Accept d v (G.view v s)

theorem count (x y : Fin k → D) [DecidablePred (p.Compatible d x y)] :
    p.minor d (p.witness d) x y =
      (univ.filter (p.Compatible d x y)).card := by
  classical
  rw [← sum_boole]
  unfold minor
  simp only [Matrix.submatrix_apply, transfer, Matrix.of_apply]
  refine sum_congr rfl fun s _ => ?_
  dsimp only [weight, witness]
  rw [prod_boole]
  by_cases h : G.view G.output s = p.label d G.output x ∧
      G.view G.input s = p.label d G.input y
  · simp [Compatible, h]
  · simp [Compatible, h]

theorem diagonal_ne (x : Fin k → D) : p.minor d (p.witness d) x x ≠ 0 := by
  classical
  rw [p.count, Nat.cast_ne_zero]
  apply Nat.ne_of_gt
  apply card_pos.mpr
  exact ⟨p.paint d x, mem_filter.mpr ⟨mem_univ _, ⟨rfl, rfl⟩,
    fun _ => Or.inr (Or.inr ⟨x, rfl⟩)⟩⟩

theorem off_diagonal (x y : Fin k → D) (h : x ≠ y) :
    p.minor d (p.witness d) x y = 0 := by
  classical
  rw [p.count, Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨_, ⟨hx, hy⟩, hp⟩ := mem_filter.mp hs
  exact h (p.agree d hx hy hp)

theorem det_witness : (p.minor d (p.witness d)).det ≠ 0 :=
  det_diagonal_block _ (p.diagonal_ne d) (p.off_diagonal d)

theorem rank_ge {T : G.Tensor D} (h : (p.minor d T).det ≠ 0) :
    Fintype.card D ^ k ≤ (G.transfer T).rank := by
  simpa using card_le_of_minor (G.transfer T) (r := p.label d G.output)
    (c := p.label d G.input) h

theorem rank_witness (q : G.Routing G.width) :
    (G.transfer (q.witness d)).rank = Fintype.card D ^ G.width :=
  le_antisymm (G.rank_le _) (q.rank_ge d (q.det_witness d))

end Wiring.Routing
end Monitored
