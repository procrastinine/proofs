module

public import Quench.Potts.Twist.Partition
public import Quench.FK.SpinThree

/-!
# The two orientations of the torus spin

With a temporal transposition one reads the mark before relabelling
the first row. With a spatial transposition only the diagonal edges
wrapping from the last site to zero are twisted. Each unnormalised
trace has the same ordinary partition function as its prefactor.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three

open Matrix Filter Topology FK Twist

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The centred colour-zero observable at one site. -/
def spinAt (j : J) : Matrix (J → Colour) (J → Colour) ℝ :=
  diagonal (fun a => spinMark (a j))

/-- Every edge from the last row to the first uses the time twist. -/
def timeCut {n : ℕ} (e : Torus.Edge n J) := wrap e.1

/-- Only the slanted edge leaving the last site uses the space twist. -/
def spaceCut {n N : ℕ} (e : Torus.Edge n (Fin N)) := !e.2.2 && wrap e.2.1

omit [Fintype J] [DecidableEq J] in
theorem time_transport (s : Equiv.Perm J) (n : ℕ) :
    Torus.transport (plain Colour s) transposition.g =
      transposition.twist (timeCut (n := n) (J := J)) := by
  funext e
  rcases e with ⟨i,j,b⟩
  cases b <;> simp [Torus.transport, Seam.twist, plain, Twist.ring, timeCut] <;> rfl

theorem space_transport (N n : ℕ) :
    Torus.transport (Twist.ring N transposition.g) 1 =
      transposition.twist (spaceCut (n := n) (N := N)) := by
  funext e
  rcases e with ⟨i,j,b⟩
  cases b <;> simp [Torus.transport, Seam.twist, Twist.ring, spaceCut]

variable (D : Twist J Colour) (h : Equiv.Perm Colour) {n : ℕ} [NeZero n]
  (χ : Torus.Edge n J → Bool) (j : J) {r : ℝ}

theorem marked_trace (hr : 0 < r) (hχ : Torus.transport D h = transposition.twist χ) :
    trace (relabel J h * spinAt j * (D.T r)^n) =
      trace ((Potts.T (C := Colour) D.next r)^n) *
        (2/3 * (Torus.model Colour D.next n hr).mean ⊥ univ
          (transposition.marked (Torus.ends D.next) χ (0,j))) := by
  rw [spinAt, Torus.trace_eq D h n hr, hχ, Torus.trace_plain Colour D.next n hr,
    spin_twist _ _ _ (0,j) (by norm_num [Torus.model, q, Colour]), mul_assoc]
  rfl

theorem temporal_trace (s : Equiv.Perm J) (n : ℕ) [NeZero n] (hr : 0 < r) :
    trace (relabel J transposition.g * spinAt j * (Potts.T s r)^n) =
      trace ((Potts.T (C := Colour) s r)^n) *
        (2/3 * (Torus.model Colour s n hr).mean ⊥ univ
          (transposition.marked (Torus.ends s) timeCut (0,j))) :=
  marked_trace (plain Colour s) _ _ j hr (time_transport s n)

theorem spatial_trace {N : ℕ} (i : Fin N) (n : ℕ) [NeZero n] (hr : 0 < r) :
    trace (spinAt i * ((Twist.ring N transposition.g).T r)^n) =
      trace ((Potts.T (C := Colour) (finRotate N) r)^n) *
        (2/3 * (Torus.model Colour (finRotate N) n hr).mean ⊥ univ
          (transposition.marked (Torus.ends (finRotate N)) spaceCut (0,i))) := by
  have he := marked_trace (Twist.ring N transposition.g) _ _ i hr (space_transport N n)
  rw [Twist.relabel_one, one_mul] at he
  exact he

theorem marked_heat_limit (E : ℝ) {t : ℝ} (ht : 0 < t)
    (cut : ∀ n, Torus.Edge n J → Bool)
    (hc : ∀ n : ℕ, Torus.transport D h = transposition.twist (cut n)) :
    Tendsto (fun n : ℕ =>
      trace (Potts.heat (C := Colour) D.next E t) *
        (2/3 * (Torus.model Colour D.next (n+1)
          (show 0 < t / ((n+1 : ℕ) : ℝ) from by positivity)).mean ⊥ univ
            (transposition.marked (Torus.ends D.next) (cut (n+1)) (0,j))))
      atTop (𝓝 (trace (relabel J h * spinAt j * D.heat E t))) := by
  have hden := Heat.trace_limit ((plain Colour D.next).heat_limit E t)
  have hnum := Heat.trace_limit ((D.heat_limit E t).const_mul (relabel J h * spinAt j))
  have hp := heat_trace_pos (C := Colour) D.next E t
  have hratio := (hnum.div hden hp.ne').comp (tendsto_add_atTop_nat 1)
  have hx := hratio.const_mul (trace (Potts.heat (C := Colour) D.next E t))
  rw [Twist.plain_heat, mul_div_cancel₀ _ hp.ne'] at hx
  refine hx.congr' ?_
  filter_upwards with m
  let d := t / ((m+1 : ℕ) : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hs := Torus.trace_plain Colour D.next (m+1) hd
  have hz : 0 < trace ((Potts.T (C := Colour) D.next d)^(m+1)) := by
    rw [hs]
    exact mul_pos (by positivity) (Model.Z_pos _ _ _)
  simp only [Function.comp_apply, Pi.div_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Twist.plain_T]
  rw [marked_trace D h (cut (m+1)) j hd (hc _), ← mul_assoc (Real.exp _) _ (2/3 * _), mul_div_cancel_left₀ _ (mul_pos
    (Real.exp_pos _) hz).ne']

end Quench.Potts.Three
