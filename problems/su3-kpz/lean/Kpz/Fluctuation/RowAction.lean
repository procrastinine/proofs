import Kpz.Fluctuation.Propagation
import Kpz.Profile.ScatterLocalReal

/-!
# A real row preserves strong convergence

On an interval, both the transformed observable and the untransformed
test can be represented using the same register. For a row which is
isometric in the thermodynamic limit, the finite comparison is exact.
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

open Kpz.Profile.Optical Kpz.Profile.Scatter.RectangleModule

variable {A : ℕ → Type} [∀ N, Fintype (A N)] [∀ N, DecidableEq (A N)] [∀ N, Nonempty (A N)]
  {a m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  {s : ℕ → ℕ} {u : ℕ → ℝ} {r v : ℝ} {b : ℕ → ℤ}
  (D : ∀ N, RectangleModule (A N) d a (s N))
  (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)

open Kpz.Profile.Cut

def across (f : ChainOp d n →⋆ₐ[ℂ] Mat α) (V : unitary (Mat α)) : Comparison d n where
  space := α
  finite := inferInstance
  dec := inferInstance
  inhabited := inferInstance
  source := (Unitary.conjStarAlgAut ℂ (Mat α) V).toStarAlgHom.comp f
  target := f

omit [NeZero d] in
lemma across_gap (f : ChainOp d n →⋆ₐ[ℂ] Mat α) (V : unitary (Mat α)) (X Y : ChainOp d n) :
    (across f V).gap X Y = normalizedHS (V.val * f X * V.valᴴ - f Y) := rfl

def sites (α : Type) [Fintype α] [DecidableEq α] (d n : ℕ) :
    ChainOp d n →⋆ₐ[ℂ] Mat (α × Cfg d n) :=
  { siteHom α (Cfg d n) with map_star' := fun X => (conjTranspose_siteHom X).symm }

def rowUnitary (G : Gate α d) (n : ℕ) : unitary (Mat (α × Cfg d n)) :=
  ⟨G.Ugᴴ,by
    rw [Unitary.mem_iff,star_eq_conjTranspose,conjTranspose_conjTranspose]
    exact ⟨G.Ug_unitary.2,G.Ug_unitary.1⟩⟩

lemma row_overlap (G : Gate α d) (b : ℤ) (X Y : ChainOp d n) :
    ⟪emb b n Y,G.Trow (emb b n X)⟫_ℂ =
      Gate.tauA ((siteHom α (Cfg d n) Y)ᴴ *
        (G.Ugᴴ * siteHom α (Cfg d n) X * G.Ug)) := by
  rw [G.inner_Trow_emb,Gate.TcU,Finite.trace_mul_ptrA,Gate.tauA,conjTranspose_siteHom,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,mul_inv]
  ring

lemma row_realized (G : Gate α d) (hi : ∀ x, ‖G.Trow x‖ = ‖x‖) : Realized G.Trow := by
  refine ⟨hi,fun b n => ⟨fun _ => across (sites α d n) (rowUnitary G n),fun X Y => ?_⟩⟩
  suffices (across (sites α d n) (rowUnitary G n)).gap X Y =
      ‖G.Trow (emb b n X) - emb b n Y‖ by rw [← this]; exact tendsto_const_nhds
  rw [across_gap]
  change normalizedHS (G.Ugᴴ * siteHom α (Cfg d n) X * (G.Ugᴴ)ᴴ - siteHom α (Cfg d n) Y) = _
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (norm_nonneg _)).mp
  rw [conjTranspose_conjTranspose,normalizedHS_sub_sq,normalizedHS_conj G.Ug_unitary.2,
    norm_site,norm_site,normalizedHS_eq_nrmA,normalizedHS_eq_nrmA,norm_sub_rev,
    norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,hi,norm_emb,norm_emb,row_overlap]
  ring

theorem rectangular_row_strong (h : Scaling s u r v) :
    Propagates (fun N => ((D N).realGate S hS ha.le ha₁ (u N)).Trow) := by
  refine OnBlocks.propagates (fun N => row_realized _ ((D N).realGate_isometry S hS ha₁ ha _)) ?_
  intro b L q hb hL _ ht
  exact rectangular_block D hS ha₁ ha h hb hL ht

end Kpz.Fluctuation
