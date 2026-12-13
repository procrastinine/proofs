module

public import Mbl.Heisenberg.Assembly.Piece

/-!
# The spectral problem on a core

Each control string gives an ordinary core Hamiltonian. Its perturbation
consists of the east term from the preceding cut, the west term from the
current one, and the exchanges untouched by either cut. Reassembly over
all control strings is an exact identity on the original volume.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator

lemma embed_smul_real {I Λ : Finset ℤ} (h : I ⊆ Λ) (r : ℝ) (X : Op I) :
    embed h (r • X) = r • embed h X := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

lemma bonds_norm_le (Λ : Finset ℤ) : ‖bonds Λ‖ ≤ Λ.card := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_card_nsmul Λ (fun i => ‖exchange Λ i‖) 1 (fun i _ => exchange_norm_le Λ i)

namespace Windows

variable {b : Grid} (w : Windows b) (u : ℝ) (hu : 2^20 ≤ u) (hB : (2:ℝ)^(6*b.B) ≤ u)
  (red : ∀ k j, (w.cut k j).Reduction u) (k : ℤ) (hk : k ∈ b.cells) (i j : Fin w.t)

def leftPiece : Piece (w.core k i j) (w.controls k i j) (w.fields k i j)
    (w.domain u k i j) u (u^1000)⁻¹ :=
  if h : 1 < k then
    Piece.cut (red (k-1) i).R (w.east_sub k hk i j h) (w.left_sites k i j h)
      (fun _ hx => hx.2.1 h) (red (k-1) i).R_congr
      (fun x z hz he => (red (k-1) i).R_control x z (w.east_control k i j h hz he))
  else Piece.zero (inv_nonneg.mpr ((show Even 1000 from ⟨500,rfl⟩).pow_nonneg u))

def rightPiece : Piece (w.core k i j) (w.controls k i j) (w.fields k i j)
    (w.domain u k i j) u (u^1000)⁻¹ :=
  if h : k < b.n then
    Piece.cut (red k j).L (w.west_sub k hk i j h) (w.right_sites k i j h)
      (fun _ hx => hx.2.2 h) (red k j).L_congr
      (fun x z hz he => (red k j).L_control x z (w.west_control k i j h hz he))
  else Piece.zero (inv_nonneg.mpr ((show Even 1000 from ⟨500,rfl⟩).pow_nonneg u))

lemma untouched_piece :
    w.untouched k i j ⊆ w.core k i j ∪ w.controls k i j :=
  (w.untouched_sub k i j).trans subset_union_left

def barePiece : Piece (w.core k i j) (w.controls k i j) (w.fields k i j)
    (w.domain u k i j) u ((u^4096)⁻¹*u) := by
  let S := w.untouched k i j
  let h := w.untouched_piece k i j
  have hp : 0 < u := by linarith [hu]
  refine Piece.constant ((u^4096)⁻¹ • embed h (bonds S))
    (IsSelfAdjoint.smul (by rfl) ((bonds_adjoint S).map _))
    ((embed_total h (bonds_total S)).smul_left _) ?_ ?_
  · intro z hz
    have hd := (w.disjoint k i j).mono_left (w.untouched_sub k i j)
    exact ((embed_supported h _).commute (Z_supported _ _)
      (disjoint_singleton_right.mpr (disjoint_right.mp hd hz))).smul_left _
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have hc := card_le_card ((w.untouched_sub k i j).trans (w.core_fields k i j))
    have hle : (S.card:ℝ) ≤ u :=
      (show (S.card:ℝ) ≤ (w.fields k i j).card by exact_mod_cast hc).trans
        (w.fields_le k hk i j hB)
    exact mul_le_mul_of_nonneg_left
      ((norm_embed_le h _).trans ((bonds_norm_le S).trans hle)) (by positivity)

def perturbation : Piece (w.core k i j) (w.controls k i j) (w.fields k i j)
    (w.domain u k i j) u ((u^1000)⁻¹ + (u^1000)⁻¹ + (u^4096)⁻¹*u) :=
  ((w.leftPiece u red k hk i j).add (w.rightPiece u red k hk i j)).add
    (w.barePiece u hu hB k hk i j)

def problem (z : Config (w.controls k i j)) :
    CoreProblem u (w.core k i j) (w.controls k i j) (w.fields k i j) :=
  (w.perturbation u hu hB red k hk i j).problem (w.disjoint k i j) (w.subset_fields k i j)
    (w.active u k i j) (w.active_measurable u k i j) (fun _ h => h.1)
    (fun _ h _ hx => w.margin k hk i j hu hB h hx) (perturbation_size hu) z

lemma problem_active (z : Config (w.controls k i j)) :
    (w.problem u hu hB red k hk i j z).active = w.active u k i j := rfl

lemma problem_domain (z : Config (w.controls k i j)) :
    (w.problem u hu hB red k hk i j z).domain = w.domain u k i j := rfl

def coreMatrix (x : Sample) : Op b.volume :=
  embed (w.core_volume k hk i j) (realDiag (energy (w.core k i j) 1 x)) +
    embed (w.support_volume k hk i j) ((w.perturbation u hu hB red k hk i j).op x)

theorem reconstruct (x : Sample) :
    controlled (w.disjoint k i j) (w.support_volume k hk i j)
      (fun z => (w.problem u hu hB red k hk i j z).matrix x) =
      w.coreMatrix u hu hB red k hk i j x := by
  let P := w.perturbation u hu hB red k hk i j
  have he : (fun z => (w.problem u hu hB red k hk i j z).matrix x) =
      ((fun _ : Config (w.controls k i j) => realDiag (energy (w.core k i j) 1 x)) +
       (fun z => sector (w.core k i j) z (P.op x))) := rfl
  rw [he,map_add,controlled_const,P.reconstruct]
  rfl

lemma coreMatrix_support (x : Sample) :
    Supported (w.core k i j ∪ w.controls k i j)
      (w.coreMatrix u hu hB red k hk i j x) := by
  rw [← w.reconstruct]
  exact controlled_supported _ _ _

theorem coreMatrix_eq (x : Sample) :
    w.coreMatrix u hu hB red k hk i j x =
      embed (w.core_volume k hk i j) (realDiag (energy (w.core k i j) 1 x)) +
        ((if h : 1 < k then
            embed ((w.east_sub k hk i j h).trans (w.support_volume k hk i j))
              ((red (k-1) i).R.op x) else 0) +
         (if h : k < b.n then
            embed ((w.west_sub k hk i j h).trans (w.support_volume k hk i j))
              ((red k j).L.op x) else 0) +
          (u^4096)⁻¹ • embed ((w.untouched_sub k i j).trans (w.core_volume k hk i j))
            (bonds (w.untouched k i j))) := by
  simp only [coreMatrix,perturbation,Piece.add,leftPiece,rightPiece,barePiece,Piece.constant,
    map_add,embed_smul_real,embed_trans]
  split_ifs <;> simp only [Piece.cut,Piece.zero,Piece.constant,map_zero,embed_trans]

end Windows
end Mbl.Heisenberg.Rotation
