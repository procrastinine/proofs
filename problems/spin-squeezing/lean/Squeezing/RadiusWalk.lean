module

public import Squeezing.RadiusShift
public import Squeezing.RadiusLocal

@[expose] public section

/-!
# Stochastic finite-range kernels and matching their averaging rows
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


structure Walk (D R s : ℕ) (ι : Type) [Fintype ι] where
  move : ι → Move D R s
  weight : ι → ℝ
  nn : ∀ i, 0 ≤ weight i
  mass : ∑ i, weight i = 1

namespace Walk
variable {ι : Type} [Fintype ι]

def reverse (w : Walk D R s ι) : Walk D R s ι := {w with move := fun k => (w.move k).reverse}

variable [NeZero L] [NeZero s]

def kernel (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) : Mat N :=
  Matrix.of fun i j => ∑ k, if (w.move k).route e i = j then w.weight k else 0

theorem reverse_kernel (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) :
    w.reverse.kernel e = (w.kernel e).transpose := by
  ext i j
  simp only [kernel,Matrix.of_apply,Matrix.transpose_apply,reverse,Move.route_reverse]

theorem nonneg (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) (i j : Fin N) :
    0 ≤ w.kernel e i j := by
  refine Finset.sum_nonneg fun k _ => ?_
  split
  · exact w.nn _
  exact le_rfl

theorem rows (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) (i : Fin N) :
    ∑ j, w.kernel e i j = 1 := by
  simp only [kernel,Matrix.of_apply]
  rw [Finset.sum_comm]
  simp [w.mass]

theorem cols (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) (j : Fin N) :
    ∑ i, w.kernel e i j = 1 := by
  have h := w.reverse.rows e j
  rwa [reverse_kernel] at h

theorem support (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) {i j : Fin N}
    (h : w.kernel e i j ≠ 0) : ∃ k, (w.move k).route e i = j := by
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨k,?_⟩
  by_contra hn
  simp [hn] at hk

theorem range (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) {i j : Fin N}
    (h : w.kernel e i j ≠ 0) : dist (e i) (e j) ≤ R := by
  obtain ⟨k,rfl⟩ := w.support e h
  rw [dist_symm]
  exact (w.move k).route_dist e i

theorem interior (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) {m : ℕ} {i j : Fin N}
    (hi : inside e R (m+1) i) (h : w.kernel e i j ≠ 0) :
    inside e R m j := by
  obtain ⟨k,rfl⟩ := w.support e h
  exact (w.move k).remains e m i hi

theorem apply (w : Walk D R s ι) (e : Fin N ≃ Sites D L s) (i : Fin N)
    {E : Type} [AddCommMonoid E] [Module ℂ E] (f : Fin N → E) :
    ∑ j, (w.kernel e i j:ℂ) • f j =
      ∑ k, (w.weight k:ℂ) • f ((w.move k).route e i) := by
  simp only [kernel,Matrix.of_apply,Complex.ofReal_sum,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single ((w.move k).route e i)]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    simp [hj.symm]
  simp

theorem linked [NeZero M] (w : Walk D R s ι) (e : Fin N ≃ Sites D L s)
    (f : Fin n ≃ Sites D M s) (h : M ≤ L) (z : Sites D L s) {m : ℕ}
    {i : Fin n} (hi : inside f R (m+1) i) :
    Linked (tile e f h z) (w.kernel e (tile e f h z i)) (w.kernel f i) := by
  constructor
  intro E _ _ g
  rw [w.apply,w.apply f i (fun j => g (tile e f h z j))]
  simp only [Move.lift_route _ e f h z m i hi]

theorem entry (w : Walk D R s ι) (e : Fin N ≃ Sites D L s)
    (h : Function.Injective fun k => (w.move k).displacement L) (i : Fin N) (k : ι) :
    w.kernel e i ((w.move k).route e i) = w.weight k := by
  simp only [kernel,Matrix.of_apply]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right]
    intro he
    have hh := congrArg e he
    rw [Move.route_at,Move.route_at] at hh
    exact hj (h (add_left_cancel hh))
  simp

theorem averages (w : Walk D R s ι) (e : Fin N ≃ Sites D L s)
    (h : Function.Injective fun k => (w.move k).displacement L) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hc : ∀ k, w.weight k ≤ d) : Averages (w.kernel e) d := by
  have he (i j) : w.kernel e i j ≤ d := by
    by_cases hz : w.kernel e i j = 0
    · exact hz.le.trans hd
    obtain ⟨k,rfl⟩ := w.support e hz
    exact (w.entry e h i k).le.trans (hc k)
  refine ⟨w.nonneg e,w.rows e,w.cols e,he,hd,hd',?_⟩
  let i : Fin N := e.symm 0
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => he i j)
  simpa only [w.rows,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

end Walk

end Cells
end Squeezing.Radius
