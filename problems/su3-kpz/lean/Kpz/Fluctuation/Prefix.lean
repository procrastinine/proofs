import Kpz.Fluctuation.Measured
import Kpz.Experiment.CountingComplex
import Kpz.TraceState.Chf

/-!
# Bounded observables of a fluctuation field

On an interval whose length is of order the square of the scale,
take products and linear combinations of unitary exponentials of
traceless spins summed over prefixes. Differences of two prefixes
give arbitrary subintervals.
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

abbrev Window (d : ℕ) (L : ℕ → ℕ) := (N : ℕ) → ChainOp d (L N)

def scale (L : ℕ → ℕ) (N : ℕ) := (L N : ℝ) / (N:ℝ)^2

def Sized (L : ℕ → ℕ) : Prop := ∃ ℓ : ℝ, Tendsto (scale L) atTop (𝓝 ℓ)

def spinSum (h : k ≤ n) (q : Mat (Fin d)) : ChainOp d n :=
  ∑ j : Fin k, loc (Fin.castLE h j) q

def wave (h : k ≤ n) (q : Mat (Fin d)) (t : ℝ) := expI (spinSum h q) t

omit [NeZero d] in
lemma prefix_adj (h : k ≤ n) (q : Mat (Fin d)) :
    (spinSum h q)ᴴ = spinSum h qᴴ := by
  simp only [spinSum,conjTranspose_sum,conjTranspose_loc]

omit [NeZero d] in
lemma wave_unitary (h : k ≤ n) {q : Mat (Fin d)} (hq : qᴴ = q) (t : ℝ) :
    wave h q t ∈ unitary (ChainOp d n) := by
  have he : (spinSum h q)ᴴ = spinSum h q := by rw [prefix_adj,hq]
  exact ⟨Kpz.TraceState.expI_unitary_left he _, Kpz.TraceState.expI_unitary_right he _⟩

lemma prefix_pad (h : k ≤ n) (q : Mat (Fin d)) (m : ℕ) :
    Finite.padR m (spinSum h q) = spinSum (h.trans (Nat.le_add_right n m)) q := by
  simp only [spinSum,map_sum,Finite.padR_loc]
  rfl

lemma wave_pad (h : k ≤ n) (q : Mat (Fin d)) (t : ℝ) (m : ℕ) :
    Finite.padR m (wave h q t) = wave (h.trans (Nat.le_add_right n m)) q t := by
  unfold wave expI
  simp only [← Complex.coe_smul]
  let f := Finite.padR (d:=d) (R:=n) m
  have hmap (A : ChainOp d n) := NormedSpace.map_exp_of_mem_ball (𝕂:=ℂ) f
    f.toLinearMap.continuous_of_finiteDimensional A
    ((NormedSpace.expSeries_radius_eq_top ℂ (ChainOp d n)).symm ▸ edist_lt_top _ _)
  dsimp only [f] at hmap
  rw [hmap,
    map_smul,map_smul,prefix_pad]

omit [NeZero d] in
lemma pad_adj (A : ChainOp d k) : (Finite.padR n A)ᴴ = Finite.padR n Aᴴ :=
  Finite.conjTranspose_embA _ _

inductive Basic : Window d L → Prop
  | one : Basic (fun _ => 1)
  | spin {M : ℕ → ℕ} (h : ∀ N, M N ≤ L N) (hM : Sized M)
      {q : Mat (Fin d)} (hq : qᴴ = q) (h₀ : ntr q = 0) (t : ℝ) :
      Basic (fun N => wave (h N) q (t / (N:ℝ)))
  | smul {X : Window d L} (c : ℂ) (hx : Basic X) : Basic (fun N => c • X N)
  | add {X Y : Window d L} (hx : Basic X) (hy : Basic Y) : Basic (fun N => X N + Y N)
  | mul {X Y : Window d L} (hx : Basic X) (hy : Basic Y) : Basic (fun N => X N * Y N)
  | adj {X : Window d L} (hx : Basic X) : Basic (fun N => (X N)ᴴ)

variable {X Y : Window d L}

lemma Basic.pad (h : Basic X) (R : ℕ → ℕ) :
    Basic (L:=fun N => L N + R N) (fun N => Finite.padR (R N) (X N)) := by
  induction h with
  | one => simp only [map_one]; exact .one
  | spin h hM hq h₀ t => simp only [wave_pad]; exact .spin _ hM hq h₀ _
  | smul c _ ih => simp only [map_smul]; exact ih.smul _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | mul _ _ ih ik => simp only [map_mul]; exact ih.mul ik
  | adj _ ih => simp only [← pad_adj]; exact ih.adj

def Controlled (X : Window d L) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ‖X N‖ ≤ c

lemma Basic.controlled (h : Basic X) : Controlled X := by
  induction h with
  | one => exact ⟨1,one_pos,Eventually.of_forall fun _ => norm_one.le⟩
  | spin h hM hq h₀ t =>
    exact ⟨1,one_pos,Eventually.of_forall fun _ => (CStarRing.norm_of_mem_unitary
      (wave_unitary _ hq _)).le⟩
  | smul c _ ih =>
    obtain ⟨a,ha,hA⟩ := ih
    refine ⟨‖c‖*a+1,by positivity,?_⟩
    filter_upwards [hA] with N hN
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  | add _ _ ih ik =>
    obtain ⟨a,ha,hA⟩ := ih
    obtain ⟨b,hb,hB⟩ := ik
    exact ⟨a+b,by positivity,(hA.and hB).mono fun _ h => (norm_add_le _ _).trans (add_le_add h.1 h.2)⟩
  | mul _ _ ih ik =>
    obtain ⟨a,ha,hA⟩ := ih
    obtain ⟨b,hb,hB⟩ := ik
    exact ⟨a*b,by positivity,(hA.and hB).mono fun _ h =>
      (norm_mul_le _ _).trans (mul_le_mul h.1 h.2 (norm_nonneg _) ha.le)⟩
  | adj _ ih =>
    obtain ⟨a,ha,hA⟩ := ih
    refine ⟨a,ha,hA.mono fun N h => ?_⟩
    rwa [Matrix.l2_opNorm_conjTranspose]

end Kpz.Fluctuation
