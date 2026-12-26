import Kpz.ThermalPressure.OriginGate

/-!
# Products of gates in a finite sweep

A sweep of a chain multiplies the gates of the register with the sites one after another. The
product is split here into factors over consecutive sites, and a factor whose sites are idle for
an operator commutes with it. A gate which exchanges the register with a site takes an operator
on the register to the site.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.LaxFamily Kpz.Yangian
open Kpz.ThermalTransport.Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.Origin

/-! ### Products of gates over consecutive sites -/

namespace Gate'

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ} (G : Kpz.Rows.Gate α d)

/-- The gates at the sites `p, …, p+n-1`, the gate at the largest site on the left. -/
def seg (p : ℕ) : ℕ → Matrix (α × Cfg d r) (α × Cfg d r) ℂ
  | 0 => 1
  | n + 1 => if h : p + n < r then G.Rg ⟨p+n,h⟩ * seg p n else seg p n

lemma seg_succ {p n : ℕ} (h : p + n < r) : seg G p (n+1) = G.Rg ⟨p+n,h⟩ * seg G p n (r := r) := by
  show (if h : p + n < r then _ else _) = _; rw [dif_pos h]

lemma seg_unitary (p : ℕ) : ∀ n : ℕ,
    (seg G p n (r := r))ᴴ * seg G p n = 1 ∧ seg G p n (r := r) * (seg G p n)ᴴ = 1
  | 0 => by simp [seg]
  | n + 1 => by
    by_cases h : p + n < r
    · rw [seg_succ G h,conjTranspose_mul]
      obtain ⟨h1,h2⟩ := seg_unitary p n
      obtain ⟨g1,g2⟩ := G.Rg_unitary ⟨p+n,h⟩
      constructor
      · rw [Matrix.mul_assoc,← Matrix.mul_assoc (G.Rg _)ᴴ,g1,Matrix.one_mul,h1]
      · rw [Matrix.mul_assoc,← Matrix.mul_assoc (seg G p n),h2,Matrix.one_mul,g2]
    · show (if h : p + n < r then _ else _)ᴴ * (if h : p + n < r then _ else _) = 1 ∧
        (if h : p + n < r then _ else _) * (if h : p + n < r then _ else _)ᴴ = 1
      rw [dif_neg h]; exact seg_unitary p n

lemma Uk_seg (p : ℕ) : ∀ n : ℕ, G.Uk (p + n) = seg G p n * G.Uk p (r := r)
  | 0 => by simp [seg]
  | n + 1 => by
    by_cases h : p + n < r
    · rw [← add_assoc,G.Uk_succ h,seg_succ G h,Uk_seg p n,Matrix.mul_assoc]
    · have e : G.Uk (p + n + 1) = G.Uk (p + n) (r := r) := by
        show (if h : p + n < r then _ else _) = _; rw [dif_neg h]
      rw [← add_assoc,e,Uk_seg p n]
      show _ = (if h : p + n < r then _ else _) * _; rw [dif_neg h]

lemma seg_bottom {p : ℕ} (hp : p < r) : ∀ n : ℕ,
    seg G p (n+1) = seg G (p+1) n * G.Rg ⟨p,hp⟩ (r := r)
  | 0 => by
    rw [seg_succ G (by simpa using hp)]
    simp [seg]
  | n + 1 => by
    by_cases h : p + 1 + n < r
    · rw [seg_succ G (show p + (n+1) < r by omega),seg_bottom hp n,seg_succ G h,Matrix.mul_assoc]
      congr 2
      apply Fin.ext
      simp only
      omega
    · have e₁ : seg G p (n + 1 + 1) = seg G p (n+1) (r := r) := by
        show (if h : p + (n+1) < r then _ else _) = _; rw [dif_neg (by omega)]
      have e₂ : seg G (p+1) (n + 1) = seg G (p+1) n (r := r) := by
        show (if h : p + 1 + n < r then _ else _) = _; rw [dif_neg h]
      rw [e₁,e₂,seg_bottom hp n]

lemma seg_commute {p : ℕ} {X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ} : ∀ n : ℕ,
    (∀ k : Fin r, p ≤ k.val → k.val < p + n → Commute X (G.Rg k)) → Commute X (seg G p n)
  | 0, _ => by simp [seg]
  | n + 1, h => by
    by_cases hn : p + n < r
    · rw [seg_succ G hn]
      exact (h ⟨p+n,hn⟩ (by simp) (by simp)).mul_right
        (seg_commute n fun k hk hk' => h k hk (by omega))
    · show Commute X (if h : p + n < r then _ else _)
      rw [dif_neg hn]
      exact seg_commute n fun k hk hk' => h k hk (by omega)

end Gate'

/-! ### Norms -/

section Products

variable {d r : ℕ} [NeZero d]

lemma norm_siteHom_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Y : Matrix β β ℂ) : ‖siteHom α β Y‖ ≤ ‖Y‖ := by
  let F : Matrix β β ℂ →⋆ₐ[ℂ] Matrix (α × β) (α × β) ℂ :=
    { siteHom α β with map_star' := fun Y => (conjTranspose_siteHom Y).symm }
  exact NonUnitalStarAlgHom.norm_apply_le F Y

end Products

/-! ### The exchange of the register with a site -/

section Exchange

variable {d r : ℕ} {G : Kpz.Rows.Gate (Fin d) d} (hG : G.R = swapM)

include hG

lemma exchange_conj (k : Fin r) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    G.Rg k * thA k X * (G.Rg k)ᴴ = thA k (swapM * X * swapM) := by
  rw [Gate.Rg,hG,← thA_conjTranspose,← map_mul,← map_mul,swapM_herm]

lemma exchange_aux (k : Fin r) (A : Matrix (Fin d) (Fin d) ℂ) :
    G.Rg k * auxHom (Fin d) (Cfg d r) A * (G.Rg k)ᴴ = siteHom (Fin d) (Cfg d r) (loc k A) := by
  rw [← thA_aux k A,exchange_conj hG,swap_aux,thA_site]

lemma exchange_site (k : Fin r) (A : Matrix (Fin d) (Fin d) ℂ) :
    G.Rg k * siteHom (Fin d) (Cfg d r) (loc k A) * (G.Rg k)ᴴ = auxHom (Fin d) (Cfg d r) A := by
  rw [← thA_site k A,exchange_conj hG,← thA_aux k A]
  congr 1
  rw [← swap_aux A]
  simp only [← Matrix.mul_assoc]
  rw [swapM_mul_swapM,Matrix.one_mul,Matrix.mul_assoc,swapM_mul_swapM,Matrix.mul_one]

end Exchange

end Kpz.ThermalPressure.Origin
