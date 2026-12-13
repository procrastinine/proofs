import Kpz.Profile.ScatterBuffer

/-!
# Cancellation of the left buffer

Insert an auxiliary exchange between two conjugations. Interchange
through the earlier sites then removes the entire buffer from the
normalized trace, leaving precisely the transfer on the tested sites.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {d r : ℕ} [NeZero d]

lemma crossed_conjugates {A B U V W : Matrix α α ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (he : W * (U * V) = (V * U) * W)
    (ha : Commute V A) (hb : Commute U B) :
    tauA ((Wᴴ * (Uᴴ * A * U) * W)ᴴ * (Vᴴ * B * V)) = tauA (Wᴴ * Aᴴ * W * B) := by
  have h₁ : U * W * Vᴴ = Vᴴ * W * U := by
    apply (IsUnit.of_mul_eq_one Vᴴ (mul_eq_one_comm.mp hv)).mul_left_cancel
    rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, ← he, Matrix.mul_assoc W,
      Matrix.mul_assoc U, mul_eq_one_comm.mp hv, Matrix.mul_one, ← Matrix.mul_assoc V,
      ← Matrix.mul_assoc V, mul_eq_one_comm.mp hv, Matrix.one_mul]
  have h₂ : Aᴴ * Vᴴ = Vᴴ * Aᴴ := by
    simpa only [conjTranspose_mul] using congrArg Matrix.conjTranspose ha.eq
  have h₃ : Wᴴ * (Uᴴ * Vᴴ) = (U*V)ᴴ * Wᴴ := by
    have h := congrArg Matrix.conjTranspose he
    rw [conjTranspose_mul W, conjTranspose_mul _ W, conjTranspose_mul V] at h
    exact h.symm
  have h₄ : (U*V)ᴴ * (U*V) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul, hv]
  rw [← Cut.trace_conjugate h₄ (Wᴴ * Aᴴ * W * B)]
  congr 1
  simp only [conjTranspose_mul Wᴴ, conjTranspose_mul _ W, conjTranspose_mul Uᴴ,
    conjTranspose_mul _ U, conjTranspose_conjTranspose]
  calc
    _ = Wᴴ * Uᴴ * Aᴴ * (U * W * Vᴴ) * B * V := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * Uᴴ * (Aᴴ * Vᴴ) * W * (U * B) * V := by rw [h₁]; simp only [Matrix.mul_assoc]
    _ = (Wᴴ * (Uᴴ * Vᴴ)) * Aᴴ * W * B * U * V := by rw [h₂, hb.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₃]; simp only [Matrix.mul_assoc]

def localPair (G H : Gate α d) (W : Matrix α α ℂ)
    (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :=
  let D := auxHom α (Cfg d r) W
  tauA (Dᴴ * (localConjugate G A)ᴴ * D * localConjugate H B)

lemma buffer_exchange (G H : Gate α d) (W : Matrix α α ℂ) (b r : ℕ)
    (h : ∀ i j : Fin (b+r), i ≠ j → Commute (G.Rg i) (H.Rg j))
    (he : auxHom α (Fin d) W * (G.R * H.R) = (H.R * G.R) * auxHom α (Fin d) W) :
    auxHom α (Cfg d (b+r)) W * (G.Uk b * H.Uk b) =
      (H.Uk b * G.Uk b) * auxHom α (Cfg d (b+r)) W := by
  rw [G.Uk_eq_Ul, H.Uk_eq_Ul, Gate.Ul, Gate.Ul, zip_words G.Rg H.Rg h (lk_nodup _),
    zip_words H.Rg G.Rg (fun _ _ h' => (h _ _ h'.symm).symm) (lk_nodup _)]
  refine intertwine_word (fun j => ?_) _
  have e := congrArg (thA j) he
  simp only [map_mul, thA_aux] at e
  exact e

theorem localPair_padding (G H : Gate α d) (W : Matrix α α ℂ) (p : ℤ) (b : ℕ)
    (h : ∀ i j : Fin (b+r), i ≠ j → Commute (G.Rg i) (H.Rg j))
    (he : auxHom α (Fin d) W * (G.R * H.R) = (H.R * G.R) * auxHom α (Fin d) W)
    (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    localPair G H W (padHom d p b r A) (padHom d p b r B) = localPair G H W A B := by
  have hx := crossed_conjugates (G.Uk_unitary b).1 (H.Uk_unitary b).1
    (buffer_exchange G H W b r h he) (conjugate_commute H G p b A
      (fun _ _ h' => (h _ _ h'.symm).symm)) (conjugate_commute G H p b B h)
  rw [conjTranspose_mul _ (auxHom _ _ W), conjTranspose_mul (auxHom _ _ W)ᴴ,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc (auxHom _ _ W)ᴴ _ (auxHom _ _ W)] at hx
  dsimp only [localPair]
  rw [padded_conjugate, padded_conjugate, hx]
  let L := extendSite α (padHom d p b r)
  have hD : auxHom α (Cfg d (b+r)) W = L (auxHom α (Cfg d r) W) :=
    (extendSite_aux _ _).symm
  have hL (X) : (L X)ᴴ = L Xᴴ := extendSite_adj _ (padHom_adj _ _) _
  rw [hD, hL, hL, ← map_mul L, ← map_mul L, ← map_mul L, Cut.trace_representation]

end Kpz.Profile.Scatter
