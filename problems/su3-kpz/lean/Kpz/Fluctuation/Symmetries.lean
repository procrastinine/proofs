import Kpz.Fluctuation.NonGaussian
import Kpz.Setting.GaugeDynamics

/-!
# Colour rotations and translations of the fluctuation field

A common change of basis on the chain preserves strong convergence. This gives a
rotation on the limiting Hilbert space which commutes with the physical group.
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

variable {G : Mat (Fin d)} (hG : G * Gᴴ = 1)

def rotateBlock (n : ℕ) : unitary (ChainOp d n) :=
  ⟨tp G, by
    constructor
    · change (tp G)ᴴ * tp G = (1 : ChainOp d n)
      rw [tp_conjTranspose, tp_mul, mul_eq_one_comm.mp hG, tp_one]
    · change tp G * (tp G)ᴴ = (1 : ChainOp d n)
      rw [tp_conjTranspose, tp_mul, hG, tp_one]⟩

theorem rotation_realized : Realized (Gam hG) := by
  refine ⟨norm_Gam hG, fun a n => ⟨fun _ =>
    across (StarAlgHom.id ℂ (ChainOp d n)) (rotateBlock hG n), fun X Y => ?_⟩⟩
  rw [Gam_emb, ← emb_sub, norm_emb]
  simp only [across_gap, rotateBlock, tp_conjTranspose, normalizedHS_eq_nrmA]
  exact tendsto_const_nhds

lemma rotate_field (q : Mat (Fin d)) (b : ℕ → ℤ) (L : ℕ → ℕ) (N : ℕ) :
    Gam hG (field q b L N) = field (G * q * Gᴴ) b L N := by
  simp only [field, qL, map_smul, map_sum, Gam_qv]

theorem rotation_strong : Propagates (fun _ => Gam hG) := by
  refine OnBlocks.propagates (fun _ => rotation_realized hG) ?_
  intro b L q hb hL _ ht
  simp only [rotate_field]
  apply strong_field hb hL
  rw [trace_mul_cycle, mul_eq_one_comm.mp hG, Matrix.one_mul, ht]

def rotation : Space d →ₗᵢ[ℂ] Space d :=
  Propagates.lift (rotation_strong hG) (fun _ => norm_Gam hG)

theorem rotation_time (hd : 2 ≤ d) (t : ℝ) (x : Space d) :
    rotation hG (flow hd t x) = flow hd t (rotation hG x) :=
  Propagates.lift_commute (rotation_strong hG) (fun _ => norm_Gam hG)
    (physical_strong hd t) (physical_iso d t) (fun _ => Gam_U hG _) x

lemma shift_strong (d : ℕ) [NeZero d] (hb : Located b) :
    Propagates (d:=d) (fun N => ShL (b N)) := fun hx => hx.translate hb

def shift (d : ℕ) [NeZero d] (hb : Located b) : Space d →ₗᵢ[ℂ] Space d :=
  Propagates.lift (shift_strong d hb) (fun N => (Sh (b N)).norm_map)

theorem shift_time (hd : 2 ≤ d) (hb : Located b) (t : ℝ) (x : Space d) :
    flow hd t (shift d hb x) = shift d hb (flow hd t x) :=
  Propagates.lift_commute (physical_strong hd t) (physical_iso d t)
    (shift_strong d hb) (fun N => (Sh (b N)).norm_map)
    (fun _ x => (swapBond d).U_Sh _ _ x) x


lemma Strong.vec_interlace (hx : Strong X) (hy : Strong Y)
    (hi : Strong (fun N => if Even N then X N else Y N)) : hx.vec = hy.vec :=
  (hx.vec_eq hy).2 (interlace_zero hx hy hi)

lemma interlace_limit {E : Type*} [TopologicalSpace E] {f g : ℕ → E} {x : E}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 x)) :
    Tendsto (fun N => if Even N then f N else g N) atTop (𝓝 x) := by
  intro V hV
  change ∀ᶠ N in atTop, (if Even N then f N else g N) ∈ V
  filter_upwards [hf.eventually hV, hg.eventually hV] with N hf hg
  split <;> assumption

def offset (x : ℝ) (N : ℕ) : ℤ :=
  cells (max x 0) N - (cells (max (-x) 0) N : ℤ)

lemma offset_limit (x : ℝ) : Tendsto (position (offset x)) atTop (𝓝 x) := by
  have h := (cells_limit (le_max_right x 0)).sub (cells_limit (le_max_right (-x) 0))
  rw [show max x 0 - max (-x) 0 = x by rcases le_total 0 x with h|h <;>
    simp [max_def] <;> split_ifs <;> linarith] at h
  exact h.congr fun N => by simp only [position, offset, Int.cast_sub, Int.cast_natCast, sub_div, scale]

def translation (d : ℕ) [NeZero d] (x : ℝ) : Space d →ₗᵢ[ℂ] Space d :=
  shift d ⟨_,offset_limit x⟩

lemma shift_vec (hb : Located b) (hx : Strong X) :
    shift d hb hx.vec = (hx.translate hb).vec :=
  Propagates.lift_vec _ _ hx

lemma translation_varying {x : ℝ} (hb : Tendsto (position b) atTop (𝓝 x)) (hx : Strong X) :
    translation d x hx.vec = (hx.translate ⟨_,hb⟩).vec := by
  erw [translation,shift_vec]
  refine Strong.vec_interlace _ _ ?_
  have h : Located (fun N => if Even N then offset x N else b N) :=
    ⟨x,(interlace_limit (offset_limit x) hb).congr fun N => by dsimp only [position]; split <;> rfl⟩
  exact (hx.translate h).congr (.of_forall fun N => by split <;> rfl)

theorem translation_add (x y : ℝ) (v : Space d) :
    translation d x (translation d y v) = translation d (x+y) v := by
  obtain ⟨X,hx,rfl⟩ := representative v
  have h : Tendsto (position fun N => offset x N + offset y N) atTop (𝓝 (x+y)) :=
    ((offset_limit x).add (offset_limit y)).congr fun N => by
      simp only [position, Int.cast_add, add_div]
  rw [translation_varying (offset_limit y), translation_varying (offset_limit x),
    translation_varying h]
  exact Strong.vec_congr _ _ fun N => Sh_add _ _ _

theorem translation_zero (v : Space d) : translation d 0 v = v := by
  obtain ⟨X,hx,rfl⟩ := representative v
  erw [translation, shift_vec]
  exact Strong.vec_congr _ _ fun N => by simp [offset,cells,Sh_zero]

theorem translation_time (hd : 2 ≤ d) (x t : ℝ) (v : Space d) :
    flow hd t (translation d x v) = translation d x (flow hd t v) :=
  shift_time hd _ t v

theorem shift_interval {a : ℕ → ℤ} (ha : Located a) (hb : Located b)
    (hL : Sized L) (ht : trace q = 0) :
    shift d hb (linearField ha hL ht) = linearField (ha.add hb) hL ht := by
  rw [linearField,shift_vec,linearField]
  exact Strong.vec_congr _ _ fun N => by simp only [field,map_smul,translate_block]

theorem rotation_interval (hb : Located b) (hL : Sized L) (ht : trace q = 0) :
    rotation hG (linearField hb hL ht) =
      linearField hb hL (show trace (G * q * Gᴴ) = 0 by
        rw [trace_mul_cycle, mul_eq_one_comm.mp hG, Matrix.one_mul, ht]) := by
  refine (Propagates.lift_vec (rotation_strong hG) (fun _ => norm_Gam hG) (strong_field hb hL ht)).trans ?_
  exact Strong.vec_congr _ _ (rotate_field hG q b L)


end Kpz.Fluctuation
