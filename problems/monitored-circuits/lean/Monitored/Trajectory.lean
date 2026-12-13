module

public import Monitored.Minor

/-!
# The exact rank of a Haar trajectory

Each consistent assignment of measured and prepared legs selects
distinct matrix entries for the remaining local patterns. At either
terminal it embeds the remaining words into the full basis. This
representation allows arbitrary gate sizes and any fixed basis pins.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Monitored.Wiring

variable {V E : Type*} (G : Wiring V E)

abbrev Site := {v : V // v ≠ G.input ∧ v ≠ G.output}

/-- The matrix indices selected by a fixed consistent record. -/
structure Record (D I O : Type*) (ι : G.Site → Type*) where
  addr : (j : G.Site) → G.Leg D j.val ↪ ι j × ι j
  inp : G.Leg D G.input ↪ I
  out : G.Leg D G.output ↪ O

namespace Record

variable {G} {D I O : Type*} {ι : G.Site → Type*} [DecidableEq V]
  (r : G.Record D I O ι)

def tensor (g : AlgebraOf ι) : G.Tensor D :=
  fun v x =>
    if h : v ≠ G.input ∧ v ≠ G.output then
      let a := r.addr ⟨v, h⟩ x
      g ⟨v, h⟩ a.1 a.2
    else 1

def realize (T : G.Tensor D) : AlgebraOf ι :=
  fun j => Matrix.of fun a b =>
    Function.extend (r.addr j) (T j.val) (fun _ => 0) (a, b)

variable [Fintype E]

theorem realize_witness {k : ℕ} (p : G.Routing k) (d : D) :
    r.tensor (r.realize (p.witness d)) = p.witness d := by
  funext v x
  unfold tensor
  split
  · rename_i h
    exact (r.addr ⟨v, h⟩).injective.extend_apply (p.witness d v) (fun _ => 0) x
  · rename_i h
    exact (p.witness_terminal d (by tauto) x).symm

variable [Fintype V] [DecidableEq E] [Fintype D] [DecidableEq D]
  [DecidableEq I] [DecidableEq O]

def kraus (g : AlgebraOf ι) : Matrix O I ℂ :=
  pad r.out r.inp (G.transfer (r.tensor g))

variable [Fintype I]

theorem rank_le (g : AlgebraOf ι) :
    (r.kraus g).rank ≤ Fintype.card D ^ G.width := by
  rw [kraus, rank_pad]
  exact G.rank_le _

theorem rank_witness (d : D) (q : G.Routing G.width) :
    (r.kraus (r.realize (q.witness d))).rank = Fintype.card D ^ G.width := by
  rw [kraus, rank_pad, realize_witness]
  exact Routing.rank_witness d q

omit [Fintype I] in
theorem entire {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A → AlgebraOf ι) (hf : ∀ j, EntireMatrix (fun x => f x j)) :
    EntireMatrix (fun x => r.kraus (f x)) := by
  unfold kraus
  apply EntireMatrix.pad
  intro i j x hx
  simp only [transfer, Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun s _ => ?_
  by_cases h : G.view G.output s = i ∧ G.view G.input s = j
  · simp only [ite_eq_left h, weight]
    refine Finset.analyticAt_fun_prod _ fun v _ => ?_
    by_cases hv : v ≠ G.input ∧ v ≠ G.output
    · simp only [tensor, dite_eq_left hv]
      exact hf ⟨v, hv⟩ _ _ x hx
    · simp only [tensor, dite_eq_right hv]
      exact analyticAt_const
  · simp only [ite_eq_right h]
    exact analyticAt_const

variable [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- The lower bound uses a nonunitary point to test a holomorphic
minor under the actual product of Haar probabilities. -/
theorem rank_ae (d : D) :
    ∀ᵐ g ∂haarGates ι, (r.kraus (entries ι g)).rank = Fintype.card D ^ G.width := by
  let q := G.routing_exists.some
  let row := fun x => r.out (q.label d G.output x)
  let col := fun x => r.inp (q.label d G.input x)
  have he : EntireMatrix r.kraus := r.entire id fun j =>
    EntireMatrix.linear (LinearMap.proj j : AlgebraOf ι →ₗ[ℂ] Matrix (ι j) (ι j) ℂ)
  let f (x : AlgebraOf ι) := ((r.kraus x).submatrix row col).det
  have hf : AnalyticOnNhd ℂ f univ := (he.submatrix row col).det
  have h : f (r.realize (q.witness d)) ≠ 0 := by
    have heq : (r.kraus (r.realize (q.witness d))).submatrix row col =
        q.minor d (q.witness d) := by
      ext x y
      simp [row, col, kraus, realize_witness, Routing.minor]
    unfold f
    rw [heq]
    exact q.det_witness d
  filter_upwards [gates_ae_ne_zero ι hf h] with g hg
  apply le_antisymm (r.rank_le _)
  simpa using card_le_of_minor (r.kraus (entries ι g)) (r := row) (c := col) hg

variable [Fintype O]

instance finite : Finite (G.Record D I O ι) := by
  let f := fun r : G.Record D I O ι => (r.addr, r.inp, r.out)
  exact Finite.of_injective f (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp [f])

/-- The event is simultaneous in every consistent record. A record can
therefore be sampled using its Born probability after drawing the gates. -/
theorem rank_all_ae (d : D) {μ : Measure (Gates ι)} (hμ : μ ≪ haarGates ι) :
    ∀ᵐ g ∂μ, ∀ a : G.Record D I O ι,
      (a.kraus (entries ι g)).rank = Fintype.card D ^ G.width :=
  hμ.ae_le (ae_all_iff.mpr fun a => a.rank_ae d)

theorem mixed_input_all_ae (d : D) {μ : Measure (Gates ι)} (hμ : μ ≪ haarGates ι) :
    ∀ᵐ g ∂μ, ∀ a : G.Record D I O ι,
      let M := a.kraus (entries ι g)
      (M * M.conjTranspose).rank = Fintype.card D ^ G.width := by
  filter_upwards [rank_all_ae (I := I) (O := O) d hμ] with g hg a
  exact (Matrix.rank_self_mul_conjTranspose _).trans (hg a)

end Record
end Monitored.Wiring
