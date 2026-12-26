import Kpz.ThermalCorrected.CoreDecomposition

/-!
# Small terms in the decomposition around a site

The configurations that reach an end of the prescribed interval have
exponentially small trace. Adding cells in front of a density preserves
this decay, because the length of a cell has an exponential moment.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalState.Block Kpz.Experiment
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {d n m a o i N y : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {T : Scale (Z η β)}
  (R : Cluster.Rates (law η β T) m)
include R

lemma prepend {s : Finset (Cell m)} {B : Cell m → Obs d n} {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ x ∈ s, y+Cell.size x ≤ N) (hn : N ≤ n)
    (hB : ∀ x ∈ s, ∃ w, w ≤ A*Real.exp (-(R.c*(N-(y+Cell.size x):ℕ))) ∧
      Weighted (y+Cell.size x) n w (B x)) :
    ∃ w, w ≤ A*R.cellMass*Real.exp (-(R.c*(N-y:ℕ))) ∧
      Weighted y n w (∑ x ∈ s, Cell.prob (law η β T) x • (cellAt η β n y x * B x)) := by
  choose! w hw hB using hB
  refine ⟨_,?_,Weighted.sum fun x hx => ((cellAt_weighted η β (by have := hs x hx; omega)).mul
    (hB x hx) (Nat.le_add_right ..) (by have := hs x hx; omega)).smul
      (Cell.positive (law η β T) x).le⟩
  have h : ∀ x ∈ s, Cell.prob (law η β T) x*(1*w x) ≤ A*Real.exp (-(R.c*(N-y:ℕ))) *
      (Cell.prob (law η β T) x*Real.exp (R.c*Cell.size x)) := by
    intro x hx
    have h₁ := hs x hx
    have he : Real.exp (-(R.c*(N-(y+Cell.size x):ℕ))) =
        Real.exp (-(R.c*(N-y:ℕ))) * Real.exp (R.c*Cell.size x) := by
      rw [← Real.exp_add,show N-(y+Cell.size x) = N-y-Cell.size x by omega,
        Nat.cast_sub (by omega)]
      congr 1
      ring
    have h₂ := hw x hx
    rw [he] at h₂
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left h₂ (Cell.positive _ x).le).trans_eq (by ring)
  refine (sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (R.cell_exp.sum_le_tsum s fun x _ =>
    mul_nonneg (Cell.positive _ x).le (Real.exp_pos _).le)
      (mul_nonneg hA (Real.exp_pos _).le)).trans_eq ?_
  change _ * R.cellMass = _
  ring

lemma beyond_at (hy : y ≤ N) (hn : N ≤ n) :
    ∃ w, w ≤ R.excess*Real.exp (-(R.c*(N-y:ℕ))) ∧
      Weighted y n w (beyond η β T m n y (n-y) (N-y)) := by
  have h := beyond_weighted (n:=n) (a:=y) (k:=n-y) (e:=N-y) η β T R (by omega) (by omega)
  rwa [show y+(n-y) = n by omega] at h

theorem leftover_weighted (hy : y ≤ i) (hi : i ≤ N) (hn : N ≤ n) :
    ∃ w, w ≤ (R.excess*(1+(1+R.cellMass)*R.cellMass))*Real.exp (-(R.c*(N-y:ℕ))) ∧
      Weighted y n w (leftover η β T m n i N y) := by
  have hE := R.excess_nonneg
  have hC := R.cellMass_nonneg
  obtain ⟨u,hu,hB⟩ := beyond_at (T:=T) R (hy.trans hi) hn
  obtain ⟨v,hv,hD⟩ := prepend R (s:=crossing m i N y) (N:=N) (y:=y)
    (A:=R.excess*(1+R.cellMass)) (by positivity)
    (fun x hx => ((mem_crossing (by omega)).mp hx).2) hn (fun x hx => by
      have hx' := ((mem_crossing (by omega)).mp hx).2
      obtain ⟨u,hu,hB⟩ := beyond_at (T:=T) R hx' hn
      obtain ⟨v,hv,hD⟩ := prepend R (s:=Cell.upTo m (N-(y+Cell.size x))) (N:=N)
        (y:=y+Cell.size x) hE (fun c hc => by have := Cell.mem_upTo.mp hc; omega) hn
        (fun c hc => beyond_at (T:=T) R (by have := Cell.mem_upTo.mp hc; omega) hn)
      exact ⟨_,(add_le_add hu hv).trans_eq (by ring),hB.add hD⟩)
  exact ⟨_,(add_le_add hu hv).trans_eq (by ring),hB.add hD⟩

theorem interior_weighted (hy : y ≤ i) (hi : i ≤ N) (hn : N ≤ n) :
    ∃ w, w ≤ (R.excess + ((law η β T).c+(law η β T).K)*R.cellMass) *
        Real.exp (-(R.c*(i-y:ℕ))) ∧
      Weighted y n w (interior η β T m n i N y) := by
  obtain ⟨u,hu,hA⟩ := across_weighted (o:=i) R hy hi hn
  obtain ⟨v,_,hB⟩ := leftover_weighted R hy hi hn
  have h : Weighted y n _ (interior η β T m n i N y) :=
    Weighted.sum fun x hx => Weighted.sum fun c hc => Weighted.sum fun c' hc' => by
      have h₁ := (mem_crossing (by omega)).mp hx
      have h₂ := Cell.mem_upTo.mp hc
      have h₃ := Cell.mem_upTo.mp hc'
      have hf := free_weighted (n:=n) (a:=y+Cell.size x+Cell.size c+Cell.size c')
        (k:=n-(y+Cell.size x+Cell.size c+Cell.size c')) η β T (by omega)
      rw [show y+Cell.size x+Cell.size c+Cell.size c'+
        (n-(y+Cell.size x+Cell.size c+Cell.size c')) = n by omega] at hf
      exact ((cellAt_weighted η β (by omega)).mul
        ((cellAt_weighted η β (by omega)).mul
          ((cellAt_weighted η β (by omega)).mul hf (by omega) (by omega))
          (by omega) (by omega)) (by omega) (by omega)).smul
        (mul_nonneg (Cell.positive _ x).le
          (mul_nonneg (Cell.positive _ c).le (Cell.positive _ c').le))
  refine ⟨_,?_,h⟩
  have he := hA.mass
  rw [across_eq hy hi hn,ntr_add,h.mass,hB.mass,← Complex.ofReal_add,Complex.ofReal_inj] at he
  have := hB.nonneg_mass
  linarith

end Kpz.ThermalTransport.FiniteRow.Renewal
