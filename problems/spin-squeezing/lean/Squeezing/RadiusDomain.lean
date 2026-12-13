module

public import Squeezing.RadiusWalk

@[expose] public section

/-!
# Comparison to periodic boxes and control of a distant spin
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


open Transfer

variable [NeZero L] [NeZero s] [NeZero M]
  {ι κ : Type} [Fintype ι] [Fintype κ] {t : ℝ}

theorem tile_shell (P : Walk D R s ι) (Q : Walk D R s κ)
    (e : Fin N ≃ Sites D L s) (f : Fin n ≃ Sites D M s)
    (h : M ≤ L) (z : Sites D L s) (Δ : ℝ) :
    Shell (insert (P.kernel e) (Q.kernel e) (P.kernel f) (Q.kernel f) Δ (tile e f h z))
      (tile e f h z) (P.kernel e) (Q.kernel e) (P.kernel f) (Q.kernel f) (inside f R) := by
  refine ⟨?_,?_,inside_nested f R,?_⟩
  · intro m i hi S hs
    exact embed_site _ hs _
  · intro m i hi
    have hx := P.reverse.linked e f h z hi
    rw [Walk.reverse_kernel,Walk.reverse_kernel] at hx
    exact ⟨P.linked e f h z hi,hx,Q.linked e f h z hi⟩
  intro m i hi j hj
  rcases hj with h1|h2|h3
  · exact P.interior f hi h1
  · exact P.reverse.interior f hi (by rwa [Walk.reverse_kernel])
  exact Q.interior f hi h3

theorem probe_shell (P : Walk D R s ι) (Q : Walk D R s κ)
    (e : Fin N ≃ Sites D L s) (i : Fin N) (Δ : ℝ) :
    Shell (probe (P.kernel e) (Q.kernel e) Δ i) (Function.Embedding.refl _)
      (P.kernel e) (Q.kernel e) (P.kernel e) (Q.kernel e)
      (fun m j => m*R < dist (e i) (e j)) := by
  refine ⟨?_,fun _ _ _ => ⟨Linked.refl _,Linked.refl _,Linked.refl _⟩,?_,?_⟩
  · intro m j hj S hs v
    have hn : j ≠ i := by
      rintro rfl
      rw [dist_self] at hj
      omega
    change site S j (occ i v) = occ i (site S j v)
    rw [←mul_apply_eq_comp,←mul_apply_eq_comp,occ,mul_sub,sub_mul,
      GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,one_mul,mul_one,
      (sites_commute S X hn).eq]
  · intro m j hj
    rw [Nat.succ_mul] at hj
    omega
  intro m j hj l hl
  have hu : dist (e j) (e l) ≤ R := by
    rcases hl with h1|h2|h3
    · exact P.range e h1
    · exact (dist_symm _ _).le.trans (P.range e h2)
    exact Q.range e h3
  have hx := dist_triangle (e i) (e l) (e j)
  rw [dist_symm (e l) (e j)] at hx
  rw [Nat.succ_mul] at hj
  omega

theorem distant (P : Walk D R s ι) (Q : Walk D R s κ) (e : Fin N ≃ Sites D L s)
    (ha : Averages (P.kernel e) d) (hb : Mixer (Q.kernel e) Δ K)
    {i j : Fin N} {m : ℕ} (hi : (3*m+2)*R < dist (e i) (e j)) (ht : 0 ≤ t) :
    ‖occ i (signal (P.kernel e) (Q.kernel e) Δ t j)‖ ≤ 4*K*envelope (16*K) m t :=
  probe_bound ha hb (Q.nonneg e) (probe_shell P Q e i Δ) hi ht

variable [NeZero k] [NeZero R]

theorem local_box (P : Walk D R s ι) (Q : Walk D R s κ) (e : Fin N ≃ Sites D L s)
    (f : Fin n ≃ Sites D (tileSide (k*R)) s) (h : tileSide (k*R) ≤ L)
    (hA : Averages (P.kernel e) d) (hB : Mixer (Q.kernel e) Δ K)
    (ha : Averages (P.kernel f) d) (hb : Mixer (Q.kernel f) Δ K)
    (c : Fin N) (ht : 0 ≤ t) :
    ‖∑ j ∈ boxes e f h (core f) c, signal (P.kernel e) (Q.kernel e) Δ t j‖ ≤
      16*K^2 * Real.sqrt n * d * budget K (n*d) t +
        slots D (k*R) s * (4*K*envelope (16*K) k t) := by
  rw [boxes,Finset.sum_image (Function.Embedding.injective _).injOn,←core_size f]
  exact compare_box hA hB (Q.nonneg e) ha hb (Q.nonneg f)
    (tile_shell P Q e f h (e c) Δ) (core_inside f) ht

end Cells
end Squeezing.Radius
