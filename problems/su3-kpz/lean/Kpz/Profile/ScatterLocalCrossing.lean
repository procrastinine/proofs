import Kpz.Profile.ScatterBufferTrace

/-!
# Scalar products of two real rows on local vectors

The isometric row sends a local input to a tracial limit of conjugated
observables. After inserting the exchange on the two registers, every
large enough finite interval gives the same crossed trace. Its value
uses only the gates on the support of the inputs.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Filter Topology Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace

namespace Kpz.Profile.Scatter

open Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d r : ℕ} [NeZero d]

def spectatorGate (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) (G : Gate α d) : Gate β d where
  R := extend (Fin d) f G.R
  unit_left := by rw [extend_adj _ hf, ← map_mul, G.unit_left, map_one]
  unit_right := by rw [extend_adj _ hf, ← map_mul, G.unit_right, map_one]

lemma spectatorGate_Ug (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) (G : Gate α d) (r : ℕ) :
    (spectatorGate f hf G).Ug (r := r) = extend (Cfg d r) f G.Ug := by
  simp only [Gate.Ug, Gate.Rg, map_list_prod, List.map_map, Function.comp_def, extend_thA]
  rfl

lemma spectator_conjugate (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) (G : Gate α d)
    (B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    localConjugate (spectatorGate f hf G) B = extend (Cfg d r) f (localConjugate G B) := by
  rw [localConjugate, localConjugate, spectatorGate_Ug, extend_adj _ hf,
    map_mul, map_mul, extend_siteHom]

lemma spectator_approaches (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ)
    (hf : ∀ A, (f A)ᴴ = f Aᴴ) (G : Gate α d) (hG : ∀ x, ‖G.Trow x‖ = ‖x‖)
    {v : Hs d} (hv : v ∈ HL (Set.Iic 0)) :
    Approaches (fun n => localConjugate (spectatorGate f hf G) (cutMat n v)) (G.Trow v) := by
  simp only [spectator_conjugate]
  exact (site_approaches G hG hv).extend f hf

def firstGate (G : Gate α d) := spectatorGate (auxHom α α) conjTranspose_auxHom G
def lastGate (G : Gate α d) := spectatorGate (siteHom α α) conjTranspose_siteHom G

lemma first_last_distinct (G H : Gate α d) (i j : Fin r) (h : i ≠ j) :
    Commute ((firstGate G).Rg i) ((lastGate H).Rg j) :=
  thA_commuting (A := (auxHom α α).mapMatrix (flatten.symm G.R))
    (B := (siteHom α α).mapMatrix (flatten.symm H.R)) (fun _ _ _ _ => aux_site_comm _ _) h

lemma finite_cut (A : Matrix (Cfg d r) (Cfg d r) ℂ) (b : ℕ) :
    cutMat (b+r) (emb (1-(r:ℤ)) r A) = padHom d (1-((b+r:ℕ):ℤ)) b r A := by
  rw [cutMat, padHom_apply, show 1 - ((b+r:ℕ):ℤ) + b = 1 - (r:ℤ) by omega]

lemma left_interval (A : Matrix (Cfg d r) (Cfg d r) ℂ) :
    emb (1-(r:ℤ)) r A ∈ HL (Set.Iic 0) :=
  HL_mono ((Iv_subset_Iic _ _).trans (Set.Iic_subset_Iic.mpr (by omega))) (emb_mem _ _)

theorem crossed_inner_zero (G H : Gate α d) (W : Matrix (α × α) (α × α) ℂ)
    (hG : ∀ x, ‖G.Trow x‖ = ‖x‖) (hH : ∀ x, ‖H.Trow x‖ = ‖x‖)
    (hW : Wᴴ * W = 1)
    (he : auxHom (α × α) (Fin d) W * ((firstGate G).R * (lastGate H).R) =
      ((lastGate H).R * (firstGate G).R) * auxHom (α × α) (Fin d) W)
    (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ⟪G.Trow (emb (1-(r:ℤ)) r A), H.Trow (emb (1-(r:ℤ)) r B)⟫_ℂ =
      localPair (firstGate G) (lastGate H) W A B := by
  have h₁ := (spectator_approaches (auxHom α α) conjTranspose_auxHom G hG
    (left_interval A)).auxiliary_conjugation hW
  have h₂ := spectator_approaches (siteHom α α) conjTranspose_siteHom H hH (left_interval B)
  apply tendsto_nhds_unique (h₁.pair_limit h₂)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop r] with n hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [finite_cut, finite_cut, conjTranspose_mul _ (auxHom _ _ _), conjTranspose_mul (auxHom _ _ _)ᴴ,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc (auxHom _ _ W)ᴴ _ (auxHom _ _ W)]
  exact (localPair_padding (firstGate G) (lastGate H) W _ b
    (first_last_distinct G H) he A B).symm

theorem crossed_inner (G H : Gate α d) (W : Matrix (α × α) (α × α) ℂ)
    (hG : ∀ x, ‖G.Trow x‖ = ‖x‖) (hH : ∀ x, ‖H.Trow x‖ = ‖x‖)
    (hW : Wᴴ * W = 1)
    (he : auxHom (α × α) (Fin d) W * ((firstGate G).R * (lastGate H).R) =
      ((lastGate H).R * (firstGate G).R) * auxHom (α × α) (Fin d) W)
    (a : ℤ) (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ⟪G.Trow (emb a r A), H.Trow (emb a r B)⟫_ℂ =
      localPair (firstGate G) (lastGate H) W A B := by
  rw [← (Sh (1-r-a)).inner_map_map, ← G.Trow_Sh, ← H.Trow_Sh, Sh_emb, Sh_emb,
    show a + (1-(r:ℤ)-a) = 1-r by omega, crossed_inner_zero G H W hG hH hW he]

end Kpz.Profile.Scatter
