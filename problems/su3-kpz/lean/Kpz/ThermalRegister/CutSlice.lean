import Kpz.ThermalRegister.CutTensor
import Kpz.ThermalRegister.CutProjection

/-!
# Restricting half tests in the product state

A matrix supported near the cut is a sum of products of a near-cut
matrix on one half and a physical matrix on the opposite half.
Consequently a half test orthogonal to all near-cut tests in that
half is orthogonal to every near-cut matrix for the product state.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] {r : ℕ} {b : Bool}

def sideWord (b : Bool) (k : ℕ) (v : Fin n → Lt d) (i : Fin n) :=
  if (if b then i.val < k else k ≤ i.val) then 0 else v i

lemma Fv_side_mul (b : Bool) (k : ℕ) (v : Fin n → Lt d) :
    Fv v = Fv (sideWord b k v) * Fv (sideWord (!b) k v) := by
  unfold Fv
  rw [tpv_mul]
  refine congrArg tpv (funext fun i => ?_)
  by_cases hi : i.val < k
  · cases b <;> simp [sideWord,hi,not_le.mpr hi,fL_zero]
  · cases b <;> simp [sideWord,hi,le_of_not_gt hi,fL_zero]

lemma comm_zeroLetter {i : Fin n} {v : Fin n → Lt d} (h : v i = 0) :
    (siteMU i).Comm (Fv v) := by
  have hc := (siteMU i).comm_ptr (Fv v)
  rwa [ptr_Fv,ite_eq_left h] at hc

lemma Half.sideWord (b : Bool) (k : ℕ) (v : Fin n → Lt d) :
    Half b k (siteHom α _ (Fv (Auxiliary.sideWord b k v))) :=
  Half.site fun _ hi => comm_zeroLetter (ite_eq_left hi)

lemma Middle.sideWord {X : Joint α d (edges n+1)} (hx : Middle n r X)
    {v : Fin (edges n+1) → Lt d} {a c : α}
    (hf : cf v (block a c X) ≠ 0) (b : Bool) :
    Middle n r (siteHom α _ (Fv (Auxiliary.sideWord b (n+2) v))) := by
  intro u i hi j l
  have hv : v i = 0 := by
    by_contra hn
    exact hf (cf_zero_site (site_block (hx u i hi) a c) hn)
  have hz : Auxiliary.sideWord b (n+2) v i = 0 := by simp [Auxiliary.sideWord,hv]
  rw [SU_E,← map_mul,← map_mul]
  exact congrArg (siteHom α _) (comm_zeroLetter hz j l)

variable [Nonempty α] {η : Bond d} {β : ℝ} {B X : Joint α d (edges n+1)}

lemma Half.local_orthogonal (hb : Half b (n+2) B)
    (ho : ∀ A ∈ localHalf α d b n r, gibbs (splitFree η α n) β (Aᴴ * B) = 0)
    (hx : Middle n r X) : gibbs (splitFree η α n) β (Bᴴ * X) = 0 := by
  have ha (A) (hA : A ∈ localHalf α d b n r) :
      gibbs (splitFree η α n) β (Bᴴ * A) = 0 := by
    have hh := gibbs_star (splitFree η α n) (Aᴴ * B) β (splitFree_herm _ _)
    rwa [ho _ hA,map_zero,conjTranspose_mul,conjTranspose_conjTranspose,eq_comm] at hh
  conv_lhs => rw [decompose X]
  simp only [Finset.mul_sum,gibbs_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_
  conv_lhs => rw [← complete (block a c X)]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum,gibbs_sum,map_smul,Matrix.smul_mul,
    Matrix.mul_smul,gibbs_smul]
  refine sum_eq_zero fun v _ => ?_
  by_cases hf : cf v (block a c X) = 0
  · rw [hf,zero_mul]
  let A := siteHom α _ (Fv (Auxiliary.sideWord b (n+2) v)) *
    auxHom α _ (Matrix.single a c (1:ℂ))
  have hA : A ∈ localHalf α d b n r := ⟨(Half.sideWord b _ _).mul (Half.aux _ _ _ _),
    (hx.sideWord hf b).mul (Middle.aux _ _ _)⟩
  rw [Fv_side_mul b (n+2) v,map_mul,
    Matrix.mul_assoc (siteHom _ _ _) (siteHom _ _ _),← aux_site_comm,
    ← Matrix.mul_assoc (siteHom _ _ _),← Matrix.mul_assoc Bᴴ,
    gibbs_half_site η β (hb.star.mul hA.1) (Half.sideWord (!b) _ _),
    ha A hA,zero_mul,mul_zero]

lemma Half.slice (η : Bond d) (β : ℝ) (hb : Half b (n+2) B) (r : ℕ) :
    ∃ D ∈ localHalf α d b n r, thermalNorm (splitFree η α n) β D ≤
        thermalNorm (splitFree η α n) β B ∧
      thermalNorm (splitFree η α n) β (B-D) ≤ thermalNorm (splitFree η α n) β B ∧
      ∀ A, Middle n r A → gibbs (splitFree η α n) β ((B-D)ᴴ * A) = 0 := by
  obtain ⟨D,hD,h₁,h₂,ho⟩ := thermal_project (localHalf α d b n r) (splitFree_herm η n) β B
  exact ⟨D,hD,h₁,h₂,fun _ h => (hb.sub hD.1).local_orthogonal ho h⟩

end Auxiliary
end Kpz.ThermalTransport
