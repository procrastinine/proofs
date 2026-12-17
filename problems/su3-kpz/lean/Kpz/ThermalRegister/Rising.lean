import Kpz.Yangian.Triangle
import Kpz.ThermalCurrent.VertexRegular

/-!
# Derivative bounds for a cubic commutator algebra

A bound M with radius D means that k successive commutators have
norm at most M D (D+g) ⋯ (D+(k−1)g). One commutator then costs D
and increases the radius by g. The product rule adds radii exactly.
This permits a generator commutator to contain a product of three
original operators, by taking g twice the original radius.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Rows Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Sparse

variable {ι τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
  {T : ι → Mat τ} {T' : ι → Mat υ} {X Y : Mat τ}
  {g D E M K : ℝ} {n : ℕ}

/-- Finite order suffices for the induction on generator commutators. -/
def Rising (T : ι → Mat τ) (g : ℝ) : ℕ → ℝ → ℝ → Mat τ → Prop
  | 0, D, M, X => 0 ≤ g ∧ 0 ≤ D ∧ ‖X‖ ≤ M
  | k+1, D, M, X => (0 ≤ g ∧ 0 ≤ D ∧ ‖X‖ ≤ M) ∧
      ∀ i, Rising T g k (D+g) (D*M) (adM (T i) X)

namespace Rising

lemma base (h : Rising T g n D M X) : 0 ≤ g ∧ 0 ≤ D ∧ ‖X‖ ≤ M := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma rate (h : Rising T g n D M X) : 0 ≤ g := h.base.1
lemma radius (h : Rising T g n D M X) : 0 ≤ D := h.base.2.1
lemma norm (h : Rising T g n D M X) : ‖X‖ ≤ M := h.base.2.2
lemma nonneg (h : Rising T g n D M X) : 0 ≤ M := (norm_nonneg _).trans h.norm

lemma diff (h : Rising T g (n+1) D M X) (i : ι) :
    Rising T g n (D+g) (D*M) (adM (T i) X) := h.2 i

lemma mono (h : Rising T g n D M X) (hd : D ≤ E) (hm : M ≤ K) :
    Rising T g n E K X := by
  induction n generalizing D E M K X with
  | zero => exact ⟨h.rate,h.radius.trans hd,h.norm.trans hm⟩
  | succ n ih =>
    exact ⟨⟨h.rate,h.radius.trans hd,h.norm.trans hm⟩,fun i =>
      ih (h.diff i) (add_le_add_left hd _) (mul_le_mul hd hm h.nonneg (h.radius.trans hd))⟩

lemma add (h : Rising T g n D M X) (k : Rising T g n D K Y) :
    Rising T g n D (M+K) (X+Y) := by
  induction n generalizing D M K X Y with
  | zero => exact ⟨h.rate,h.radius,(norm_add_le ..).trans (add_le_add h.norm k.norm)⟩
  | succ n ih =>
    refine ⟨⟨h.rate,h.radius,(norm_add_le ..).trans (add_le_add h.norm k.norm)⟩,fun i => ?_⟩
    rw [map_add,mul_add]
    exact ih (h.diff i) (k.diff i)

lemma sub (h : Rising T g n D M X) (k : Rising T g n D K Y) :
    Rising T g n D (M+K) (X-Y) := by
  induction n generalizing D M K X Y with
  | zero => exact ⟨h.rate,h.radius,(norm_sub_le ..).trans (add_le_add h.norm k.norm)⟩
  | succ n ih =>
    refine ⟨⟨h.rate,h.radius,(norm_sub_le ..).trans (add_le_add h.norm k.norm)⟩,fun i => ?_⟩
    rw [map_sub,mul_add]
    exact ih (h.diff i) (k.diff i)

lemma smul (h : Rising T g n D M X) (z : ℂ) :
    Rising T g n D (‖z‖*M) (z • X) := by
  induction n generalizing D M X with
  | zero => exact ⟨h.rate,h.radius,(norm_smul z X).trans_le
      (mul_le_mul_of_nonneg_left h.norm (norm_nonneg _))⟩
  | succ n ih =>
    refine ⟨⟨h.rate,h.radius,(norm_smul z X).trans_le
      (mul_le_mul_of_nonneg_left h.norm (norm_nonneg _))⟩,fun i => ?_⟩
    rw [map_smul,mul_left_comm D]
    exact ih (h.diff i)

lemma lower (h : Rising T g (n+1) D M X) : Rising T g n D M X := by
  induction n generalizing D M X with
  | zero => exact h.base
  | succ n ih => exact ⟨h.base,fun i => ih (h.diff i)⟩

lemma mul (h : Rising T g n D M X) (k : Rising T g n E K Y) :
    Rising T g n (D+E) (M*K) (X*Y) := by
  induction n generalizing D E M K X Y with
  | zero => exact ⟨h.rate,add_nonneg h.radius k.radius,
      (norm_mul_le ..).trans (mul_le_mul h.norm k.norm (norm_nonneg _) h.nonneg)⟩
  | succ n ih =>
    refine ⟨⟨h.rate,add_nonneg h.radius k.radius,
      (norm_mul_le ..).trans (mul_le_mul h.norm k.norm (norm_nonneg _) h.nonneg)⟩,fun i => ?_⟩
    have h' : Rising T g n D M X := h.lower
    have k' : Rising T g n E K Y := k.lower
    rw [ad_mul,show (D+E)*(M*K) = D*M*K+M*(E*K) by ring]
    exact add ((ih (h.diff i) k').mono (by linarith) le_rfl)
      ((ih h' (k.diff i)).mono (by linarith) le_rfl)

lemma constant (T : ι → Mat τ) (hg : 0 ≤ g) (hd : 0 ≤ D) (hm : ‖X‖ ≤ M)
    (hc : ∀ i, Commute (T i) X) :
    Rising T g n D M X := by
  induction n generalizing D M X with
  | zero => exact ⟨hg,hd,hm⟩
  | succ n ih =>
    refine ⟨⟨hg,hd,hm⟩,fun i => ?_⟩
    rw [ad_eq_zero (hc i).eq]
    exact ih (add_nonneg hd hg) ((norm_zero).trans_le
      (mul_nonneg hd ((norm_nonneg _).trans hm))) (fun _ => Commute.zero_right _)

lemma lift {L : Mat τ →ₗ[ℂ] Mat υ} (h : Rising T g n D M X)
    (hc : ∀ a Z, L (adM (T a) Z) = adM (T' a) (L Z))
    (hb : ∀ Z, ‖L Z‖ ≤ K * ‖Z‖) (hk : 0 ≤ K) :
    Rising T' g n D (K*M) (L X) := by
  induction n generalizing D M X with
  | zero => exact ⟨h.rate,h.radius,(hb _).trans (mul_le_mul_of_nonneg_left h.norm hk)⟩
  | succ n ih =>
    refine ⟨⟨h.rate,h.radius,(hb _).trans (mul_le_mul_of_nonneg_left h.norm hk)⟩,fun i => ?_⟩
    rw [←hc,mul_left_comm D]
    exact ih (h.diff i)

lemma adjoint (h : Rising T g n D M X) (ht : ∀ i, (T i)ᴴ = T i) :
    Rising T g n D M Xᴴ := by
  induction n generalizing D M X with
  | zero => exact ⟨h.rate,h.radius,(l2_opNorm_conjTranspose X).trans_le h.norm⟩
  | succ n ih =>
    refine ⟨⟨h.rate,h.radius,(l2_opNorm_conjTranspose X).trans_le h.norm⟩,fun i => ?_⟩
    have he := (ih (h.diff i)).smul (-1)
    rw [show ‖(-1:ℂ)‖ = 1 by norm_num,one_mul,neg_one_smul,ad_apply,conjTranspose_sub,
      conjTranspose_mul,conjTranspose_mul,ht,neg_sub] at he
    exact he

lemma sharpen (h : Rising T g n D M X) (hn : ‖X‖ ≤ 1)
    (hd : D ≤ E) (hm : D*M ≤ E) : Rising T g n E 1 X := by
  cases n with
  | zero => exact ⟨h.rate,h.radius.trans hd,hn⟩
  | succ n => exact ⟨⟨h.rate,h.radius.trans hd,hn⟩,fun i =>
      (h.diff i).mono (add_le_add_left hd _) (by rwa [mul_one])⟩

lemma sum {κ : Type} {f : κ → Mat τ} {u : κ → ℝ} {s : Finset κ}
    (hg : 0 ≤ g) (hd : 0 ≤ D)
    (hf : ∀ i ∈ s, Rising T g n D (u i) (f i)) :
    Rising T g n D (∑ i ∈ s, u i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact constant T hg hd (norm_zero.le) (fun _ => Commute.zero_right _)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hf i (mem_insert_self ..)).add
      (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

lemma ad (h : Rising T g n D M X) (k : Rising T g n E K Y) :
    Rising T g n (D+E) (2*M*K) (adM X Y) := by
  rw [ad_apply]
  exact ((h.mul k).sub ((k.mul h).mono (le_of_eq (add_comm _ _)) le_rfl)).mono
    le_rfl (le_of_eq (by ring))

end Rising

/-- Simultaneous estimates for derivatives of every order. -/
def Growth (T : ι → Mat τ) (g D M : ℝ) (X : Mat τ) : Prop :=
  ∀ n, Rising T g n D M X

namespace Growth

lemma rate (h : Growth T g D M X) : 0 ≤ g := (h 0).rate
lemma radius (h : Growth T g D M X) : 0 ≤ D := (h 0).radius
lemma norm (h : Growth T g D M X) : ‖X‖ ≤ M := (h 0).norm
lemma nonneg (h : Growth T g D M X) : 0 ≤ M := (h 0).nonneg

lemma diff (h : Growth T g D M X) (i : ι) :
    Growth T g (D+g) (D*M) (adM (T i) X) := fun n => (h (n+1)).diff i

lemma mono (h : Growth T g D M X) (hd : D ≤ E) (hm : M ≤ K) :
    Growth T g E K X := fun n => (h n).mono hd hm

lemma add (h : Growth T g D M X) (k : Growth T g D K Y) :
    Growth T g D (M+K) (X+Y) := fun n => (h n).add (k n)

lemma sub (h : Growth T g D M X) (k : Growth T g D K Y) :
    Growth T g D (M+K) (X-Y) := fun n => (h n).sub (k n)

lemma smul (h : Growth T g D M X) (z : ℂ) :
    Growth T g D (‖z‖*M) (z • X) := fun n => (h n).smul z

lemma mul (h : Growth T g D M X) (k : Growth T g E K Y) :
    Growth T g (D+E) (M*K) (X*Y) := fun n => (h n).mul (k n)

lemma ad (h : Growth T g D M X) (k : Growth T g E K Y) :
    Growth T g (D+E) (2*M*K) (adM X Y) := fun n => (h n).ad (k n)

lemma adjoint (h : Growth T g D M X) (ht : ∀ i, (T i)ᴴ = T i) :
    Growth T g D M Xᴴ := fun n => (h n).adjoint ht

lemma sharpen (h : Growth T g D M X) (hn : ‖X‖ ≤ 1)
    (hd : D ≤ E) (hm : D*M ≤ E) : Growth T g E 1 X := fun n => (h n).sharpen hn hd hm

lemma constant (T : ι → Mat τ) (hg : 0 ≤ g) (hd : 0 ≤ D) (hm : ‖X‖ ≤ M)
    (hc : ∀ i, Commute (T i) X) : Growth T g D M X :=
  fun _ => Rising.constant T hg hd hm hc

lemma lift {L : Mat τ →ₗ[ℂ] Mat υ} (h : Growth T g D M X)
    (hc : ∀ a Z, L (adM (T a) Z) = adM (T' a) (L Z))
    (hb : ∀ Z, ‖L Z‖ ≤ K * ‖Z‖) (hk : 0 ≤ K) :
    Growth T' g D (K*M) (L X) := fun n => (h n).lift hc hb hk

lemma sum {κ : Type} {f : κ → Mat τ} {u : κ → ℝ} {s : Finset κ}
    (hg : 0 ≤ g) (hd : 0 ≤ D)
    (hf : ∀ i ∈ s, Growth T g D (u i) (f i)) :
    Growth T g D (∑ i ∈ s, u i) (∑ i ∈ s, f i) :=
  fun _ => Rising.sum hg hd (fun i hi => hf i hi _)

end Growth

end Kpz.ThermalCurrent.Sparse

