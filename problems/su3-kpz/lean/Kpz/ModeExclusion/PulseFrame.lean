import Kpz.ModeExclusion.PulseTrain

/-!
# Interchange and the scalar insertion in the physical gates
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

variable {E : Mat (ι × κ)}

omit [Nonempty ι] [Nonempty κ] [NeZero d] in
lemma lift_centered (κ : Type) [Fintype κ] [DecidableEq κ] (R : RectangleModule ι d a s) :
    eA1 κ d (flatten R.centered) = frontAxis κ R := by
  ext ⟨⟨x,y⟩,i⟩ ⟨⟨x',y'⟩,j⟩
  rw [eA1_apply,flatten_apply]
  change _ = (auxHom ι κ (R.centered i j)) (x,y) (x',y')
  simp [auxHom_apply,Matrix.one_apply]

theorem Tangent.frame
    (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
    (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b) :
    let G := R.realGate S hS ha ha₁ 0
    let H := W.realGate S hS hb hb₁ v
    let A := eA1 κ d G.R
    let B := eB1 ι d H.R
    let P := (directed G H).R
    joint d E * (A * B) = (B * A) * joint d E ∧
      (halfWidth a s:ℂ)^2 • (joint d D - Pᴴ * joint d D * P) =
        Bᴴ * eA1 κ d (flatten R.centered) * B -
        (joint d E)ᴴ * eA1 κ d (flatten R.centered) * joint d E := by
  intro G H A B P
  obtain ⟨g,hg⟩ : ∃ g : ℂ, A = g • frontAxis κ R := by
    unfold A G
    rw [realGate_R,R.rof,map_smul,Cut.first_factor,spectral_phase]
    simp only [phase,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero,smul_smul]
    exact ⟨_, rfl⟩
  obtain ⟨c,hc⟩ : ∃ c : ℂ, B = c • phase (backAxis ι W) v := by
    unfold B H
    rw [realGate_R,W.rof,map_smul,Cut.last_factor,spectral_phase,smul_smul]
    exact ⟨_,rfl⟩
  refine ⟨?_,?_⟩
  · rw [hg,hc,smul_mul_smul_comm,smul_mul_smul_comm,Matrix.mul_smul,Matrix.smul_mul,
      exchange_zero h.exchange,mul_comm g]
  · rw [lift_centered]
    have hb' : B * Bᴴ = 1 := by
      change gB ι H.R * (gB ι H.R)ᴴ = 1
      rw [gB_conjTranspose,← map_mul,H.unit_right,map_one]
    refine h.one_site (front_radius R ha ha₁) (g := g) ?_ hc (directed G H).unit_left hb'
    rw [show P = A * B from directed_gate _ _,hg,Matrix.smul_mul]

end Kpz.ModeExclusion.Quantum
