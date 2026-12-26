import Kpz.Fluctuation.Tests

/-!
# Bounded multiplication of field tests

All local identities may be evaluated in one sufficiently large box
at each scale. The bound on multiplication by a fixed test is uniform
in the size of that box and eventually uniform in the scale.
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

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

def testBox (x : TestSeq d) (N m : ℕ) :=
  toMat (-(m:ℤ)) (2*m+1) (x.val N)

lemma eval_box (x : TestSeq d) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, emb (-(m:ℤ)) (2*m+1) (testBox x N m) = x.val N := by
  obtain ⟨b,L,F,_,_,_,he⟩ := istest x
  let f : Factors d := ⟨b N,L N,F N,F N⟩
  unfold testBox
  rw [← he]
  exact f.eventually_fixed.mono fun _ h => h.1

def TestBound (x : TestSeq d) (C : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ᶠ m in atTop, ‖testBox x N m‖ ≤ C

lemma test_bound (x : TestSeq d) : ∃ C : ℝ, 0 < C ∧ TestBound x C := by
  obtain ⟨b,L,F,_,_,hF,he⟩ := istest x
  obtain ⟨C,hC,h⟩ := hF.controlled
  refine ⟨C,hC,h.mono fun N hN => ?_⟩
  let f : Factors d := ⟨b N,L N,F N,F N⟩
  unfold testBox
  rw [← he]
  exact f.eventually_fixed.mono fun _ h => h.2.2.2.1.trans hN

lemma times_val (x y : TestSeq d) (N : ℕ) :
    (times x y).val N = localProduct (x.val N) (y.val N) := rfl

lemma adj_val (x : TestSeq d) (N : ℕ) : (adj x).val N = localAdjoint (x.val N) := rfl

lemma times_add (x y z : TestSeq d) : times x (y+z) = times x y + times x z := by
  apply Subtype.ext
  funext N
  obtain ⟨m,hx,hy,hz⟩ := ((eval_box x N).and ((eval_box y N).and (eval_box z N))).exists
  change localProduct (x.val N) (y.val N+z.val N) =
    localProduct (x.val N) (y.val N) + localProduct (x.val N) (z.val N)
  rw [← hx,← hy,← hz,← emb_add,product_emb,product_emb,product_emb,Matrix.mul_add,emb_add]

lemma times_smul (x y : TestSeq d) (z : ℂ) : times x (z • y) = z • times x y := by
  apply Subtype.ext
  funext N
  obtain ⟨m,hx,hy⟩ := ((eval_box x N).and (eval_box y N)).exists
  change localProduct (x.val N) (z • y.val N) = z • localProduct (x.val N) (y.val N)
  rw [← hx,← hy,← emb_smul,product_emb,product_emb,Matrix.mul_smul,emb_smul]

lemma times_assoc (x y z : TestSeq d) : times (times x y) z = times x (times y z) := by
  apply Subtype.ext
  funext N
  obtain ⟨m,hx,hy,hz⟩ := ((eval_box x N).and ((eval_box y N).and (eval_box z N))).exists
  simp only [times_val,← hx,← hy,← hz,product_emb,Matrix.mul_assoc]

lemma times_vacuum (x : TestSeq d) : times x (vacuum d) = x := by
  apply Subtype.ext
  funext N
  obtain ⟨m,hx⟩ := (eval_box x N).exists
  change localProduct (x.val N) Kpz.Setting.one = _
  rw [← hx,← Kpz.TraceState.setting_emb_one (-(m:ℤ)) (2*m+1),product_emb,Matrix.mul_one]

lemma norm_vacuum (d : ℕ) [NeZero d] : ‖realize d (vacuum d)‖ = 1 :=
  tendsto_nhds_unique (istest (vacuum d)).strong.vec_norm
    (tendsto_const_nhds.congr fun _ => (norm_ew (0:Word d)).symm)

lemma times_bound {x : TestSeq d} {C : ℝ} (hx : TestBound x C) (y : TestSeq d) :
    ‖realize d (times x y)‖ ≤ C * ‖realize d y‖ := by
  apply le_of_tendsto_of_tendsto (istest (times x y)).strong.vec_norm
    ((istest y).strong.vec_norm.const_mul C)
  filter_upwards [hx] with N hn
  obtain ⟨m,hm,h₁,h₂⟩ := (hn.and ((eval_box x N).and (eval_box y N))).exists
  rw [times_val,← h₁,← h₂,product_emb,norm_emb,norm_emb]
  exact (nrmA_mul_left_le _ _).trans (mul_le_mul_of_nonneg_right hm
    (by rw [← norm_emb (-(m:ℤ))];exact norm_nonneg _))

lemma times_inner (x y z : TestSeq d) :
    ⟪realize d (times x y),realize d z⟫_ℂ = ⟪realize d y,realize d (times (adj x) z)⟫_ℂ := by
  apply tendsto_nhds_unique ((istest (times x y)).strong.vec_inner (istest z).strong)
  refine ((istest y).strong.vec_inner (istest (times (adj x) z)).strong).congr fun N => ?_
  obtain ⟨m,hx,hy,hz⟩ := ((eval_box x N).and ((eval_box y N).and (eval_box z N))).exists
  simp only [times_val,adj_val,←hx,←hy,←hz,adjoint_emb,product_emb,inner_emb,
    conjTranspose_mul,Matrix.mul_assoc]

def multiplyTest (x : TestSeq d) : TestSeq d →ₗ[ℂ] Space d where
  toFun y := realize d (times x y)
  map_add' y z := by rw [times_add,map_add]
  map_smul' c y := by rw [times_smul,map_smul]; rfl

def multiplier (x : TestSeq d) : Space d →L[ℂ] Space d :=
  (multiplyTest x).extendOfNorm (realize d)

lemma multiplier_test (x y : TestSeq d) :
    multiplier x (realize d y) = realize d (times x y) := by
  obtain ⟨C,_,hC⟩ := test_bound x
  exact (multiplyTest x).extendOfNorm_eq (realize_dense d) ⟨C,times_bound hC⟩ y

lemma multiplier_vacuum (x : TestSeq d) : multiplier x (realize d (vacuum d)) = realize d x := by
  rw [multiplier_test,times_vacuum]

end Kpz.Fluctuation
