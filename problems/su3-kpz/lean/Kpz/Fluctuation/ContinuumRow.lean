import Kpz.Fluctuation.Symmetries
import Kpz.Fluctuation.TemporalRows

/-!
# Rectangular rows on the fluctuation space

Both orientations of a rectangular row have isometric limits. Interlacing
sequences identifies the limit from the scaled width and rapidity alone.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open MeasureTheory Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
variable {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  (hS : IsDefiningSU S) {s k' : ℕ → ℕ} {u z : ℕ → ℝ} {r v ε : ℝ}

def microRow (i : Fin (d-1)) (o : Bool) (j : ℕ) (u : ℝ) :=
  orientedRow (rectangularRows S hS) ((i,j),o) u

lemma micro_unitary (i : Fin (d-1)) (o : Bool) (j : ℕ) (u : ℝ) :
    microRow hS i o j u ∈ unitary (Hs d →L[ℂ] Hs d) := by
  have h := rectangular_unitary hS (i,j) u
  cases o
  · change star (rectangularRows S hS (i,j) u) ∈ unitary _
    exact ⟨by rw [star_star]; exact h.2, by rw [star_star]; exact h.1⟩
  · exact h

lemma micro_inverse (i : Fin (d-1)) (o : Bool) (j : ℕ) (u : ℝ) :
    star (microRow hS i o j u) = microRow hS i (!o) j u := by
  cases o
  · exact star_star _
  · rfl

lemma micro_iso (i : Fin (d-1)) (o : Bool) (s : ℕ → ℕ) (u : ℕ → ℝ) :
    Isometric (fun N => microRow hS i o (s N) (u N)) :=
  fun N => ContinuousLinearMap.norm_map_of_mem_unitary (micro_unitary hS i o (s N) (u N))

def rowLimit (i : Fin (d-1)) (o : Bool) (h : Scaling (fun N => s N + 1) u r v) :
    Space d →ₗᵢ[ℂ] Space d :=
  Propagates.lift (oriented_strong hS i o h) (micro_iso hS i o s u)

lemma rowLimit_vec (i : Fin (d-1)) (o : Bool) (h : Scaling (fun N => s N + 1) u r v)
    (hx : Strong X) :
    rowLimit hS i o h hx.vec = (oriented_strong hS i o h hx).vec :=
  Propagates.lift_vec (oriented_strong hS i o h) _ hx

theorem rowLimit_inverse (i : Fin (d-1)) (o : Bool) (h : Scaling (fun N => s N + 1) u r v)
    (x : Space d) : rowLimit hS i (!o) h (rowLimit hS i o h x) = x := by
  obtain ⟨X,hx,rfl⟩ := representative x
  rw [rowLimit_vec,rowLimit_vec]
  refine Strong.vec_congr _ _ fun N => ?_
  have hinv := (micro_unitary hS i o (s N) (u N)).1
  rw [micro_inverse] at hinv
  exact DFunLike.congr_fun hinv (X N)

lemma micro_commute (i : Fin (d-1)) (o : Bool) (j : ℕ) (u : ℝ)
    {T : Hs d →L[ℂ] Hs d} (hc : Commute (rectangularRows S hS (i,j) u) T) :
    Commute (microRow hS i o j u) T := by
  cases o
  · let A := rectangularRows S hS (i,j) u
    have h := rectangular_unitary hS (i,j) u
    change star A * T = T * star A
    calc
      _ = star A * (T * A) * star A := by rw [mul_assoc, mul_assoc,h.2,mul_one]
      _ = _ := by rw [← hc.eq, ← mul_assoc,h.1,one_mul]
  · exact hc

theorem rowLimit_time (hd : 2 ≤ d) (hP : S.h = swapM) (i : Fin (d-1)) (o : Bool)
    (h : Scaling (fun N => s N + 1) u r v) (t : ℝ) (x : Space d) :
    rowLimit hS i o h (flow hd t x) = flow hd t (rowLimit hS i o h x) :=
  Propagates.lift_commute (oriented_strong hS i o h) (micro_iso hS i o s u)
    (physical_strong hd t) (physical_iso d t)
    (fun N => DFunLike.congr_fun (micro_commute hS i o (s N) (u N)
      (rectangular_time hS hP _ _ ((N:ℝ)^3*t))).eq) x

theorem rowLimit_shift (hb : Located b) (i : Fin (d-1)) (o : Bool)
    (h : Scaling (fun N => s N + 1) u r v) (x : Space d) :
    rowLimit hS i o h (shift d hb x) = shift d hb (rowLimit hS i o h x) := by
  refine Propagates.lift_commute (oriented_strong hS i o h) (micro_iso hS i o s u)
    (shift_strong d hb) (fun N => (Sh (b N)).norm_map) (fun N =>
      DFunLike.congr_fun (micro_commute hS i o (s N) (u N) ?_).eq) x
  obtain ⟨α,_,_,_,G,_,hG⟩ := rectangularRows_real S hS (i,s N)
  rw [(hG (u N)).1]
  exact ContinuousLinearMap.ext fun y => (G (u N)).Trow_Sh _ y

theorem rowLimit_commute {a w : ℝ} (i j : Fin (d-1)) (o l : Bool)
    (h : Scaling (fun N => s N + 1) u r v) (g : Scaling (fun N => k' N + 1) z a w)
    (x : Space d) :
    rowLimit hS i o h (rowLimit hS j l g x) = rowLimit hS j l g (rowLimit hS i o h x) :=
  Propagates.lift_commute (oriented_strong hS i o h) (micro_iso hS i o s u)
    (oriented_strong hS j l g) (micro_iso hS j l k' z)
    (fun N => DFunLike.congr_fun (micro_commute hS i o (s N) (u N)
      (micro_commute hS j l (k' N) (z N) (rectangular_commute hS _ _ _ _)).symm).eq) x


lemma rowLimit_unique (i : Fin (d-1)) (o : Bool)
    (h : Scaling (fun N => s N + 1) u r v) (g : Scaling (fun N => k' N + 1) z r v)
    (x : Space d) : rowLimit hS i o h x = rowLimit hS i o g x := by
  obtain ⟨X,hx,rfl⟩ := representative x
  rw [rowLimit_vec,rowLimit_vec]
  refine Strong.vec_interlace _ _ ?_
  let j := fun N => if Even N then s N else k' N
  let w := fun N => if Even N then u N else z N
  have hs : Scaling (fun N => j N + 1) w r v := by
    refine ⟨(interlace_limit h.width g.width).congr fun N => ?_,
      (interlace_limit h.rapidity g.rapidity).congr fun N => ?_,h.positive⟩
    · dsimp only [j]; split <;> rfl
    · dsimp only [w]; split <;> rfl
  refine (oriented_strong hS i o hs hx).congr (.of_forall fun N => ?_)
  dsimp only [w,j]; split <;> rfl

open scoped Classical

def continuumRow (i : Fin (d-1)) (o : Bool) (he : 0 < ε) (p : Place) :
    Space d →ₗᵢ[ℂ] Space d :=
  if hp : p ∈ Shear.upper then
    rowLimit hS i o (s:=fun N => ⌊(N:ℝ)*ε*p.1⌋₊-1) (temporal_scale he hp)
  else LinearIsometry.id

lemma continuumRow_eq (i : Fin (d-1)) (o : Bool) (he : 0 < ε)
    {p : Place} (hp : p ∈ Shear.upper) :
    continuumRow hS i o he p =
      rowLimit hS i o (s:=fun N => ⌊(N:ℝ)*ε*p.1⌋₊-1) (temporal_scale he hp) :=
  by simp only [continuumRow, dite_eq_left hp]

theorem continuumRow_time (hd : 2 ≤ d) (hP : S.h = swapM) (i : Fin (d-1))
    (o : Bool) (he : 0 < ε) (p : Place) (t : ℝ) (x : Space d) :
    continuumRow hS i o he p (flow hd t x) = flow hd t (continuumRow hS i o he p x) := by
  unfold continuumRow
  split
  · exact rowLimit_time hS hd hP _ _ _ _ _
  · rfl

theorem continuumRow_shift (hb : Located b) (i : Fin (d-1))
    (o : Bool) (he : 0 < ε) (p : Place) (x : Space d) :
    continuumRow hS i o he p (shift d hb x) = shift d hb (continuumRow hS i o he p x) := by
  unfold continuumRow
  split
  · exact rowLimit_shift hS hb _ _ _ _
  · rfl

theorem continuumRow_inverse (i : Fin (d-1)) (o : Bool) (he : 0 < ε)
    (p : Place) (x : Space d) :
    continuumRow hS i (!o) he p (continuumRow hS i o he p x) = x := by
  unfold continuumRow
  split
  · exact rowLimit_inverse hS i o _ _
  · rfl

theorem continuumRow_commute {δ : ℝ} (i j : Fin (d-1)) (o l : Bool)
    (he : 0 < ε) (hd : 0 < δ) (p q : Place) (x : Space d) :
    continuumRow hS i o he p (continuumRow hS j l hd q x) =
      continuumRow hS j l hd q (continuumRow hS i o he p x) := by
  unfold continuumRow
  split
  · split
    · exact rowLimit_commute hS i j o l _ _ _
    · rfl
  · rfl

end Kpz.Fluctuation
