import Kpz.ThermalCells.ProbeTrace

/-!
# Exchanging the probe at the last ordinary site

An arbitrary matrix initially couples two registers. Only the second
register is moved along the physical sites. A final swap places all
remaining dependence on that register at the next site.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Probe

open Displacement
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

variable [NeZero L] [NeZero d]

omit [NeZero d] [NeZero L] in
lemma commute_adjoint {ι : Type} [Fintype ι] [DecidableEq ι] {X W : Mat ι}
    (h : Commute X W) (hu : W*Wᴴ = 1) : Commute X Wᴴ := by
  have e := congrArg (fun A => Wᴴ * A * Wᴴ) h.eq
  simp only [← Matrix.mul_assoc, mul_eq_one_comm.mp hu, Matrix.one_mul] at e
  rw [Matrix.mul_assoc _ W Wᴴ,hu,Matrix.mul_one] at e
  exact e.symm

omit [NeZero d] [NeZero L] in
lemma pass (P : register d L) (X : PairM α (Fin d)) {j : Fin L}
    (hp : ∀ A : One d, Commute (siteHom (Fin d) _ (loc j A)) P)
    (hu : P * Pᴴ = 1) (A : One d) :
    Commute (eB2 α (siteHom (Fin d) _ (loc j A)))
      (Ad (eB2 α P) (auxHom _ _ X)) := by
  have he : Commute (eB2 α (siteHom (Fin d) (Cfg d L) (loc j A)))
      (auxHom _ _ X) := by
    rw [eB2_site]
    exact (aux_site_comm _ _).symm
  rw [Ad,← eB2_conjTranspose]
  exact (((hp A).map _).mul_right he).mul_right ((commute_adjoint (hp A) hu).map _)

def moved (i : Fin L) (m : ℕ) (X : ℝ → PairM α (Fin d)) (z : ℝ) :=
  Ad (eB2 α (walk Q i m z)) (auxHom _ _ (X z))

def stopped (i : Fin L) (m : ℕ) (X : ℝ → PairM α (Fin d)) (z : ℝ) :=
  Ad (eB2 α (exchangeAt (i+(m : Fin L)))) (moved Q i m X z)

variable {i j : Fin L} {X : ℝ → PairM α (Fin d)}

lemma away (h : j ∉ segment i m) (X : ℝ → PairM α (Fin d)) (z : ℝ) (A : One d) :
    Commute (eB2 α (siteHom (Fin d) _ (loc j A))) (moved Q i m X z) :=
  pass _ _ (monodromy_disjoint _ h) (walk_unit Q i m z) A

lemma stopped_free (hm : m < L) (X : ℝ → PairM α (Fin d)) (i : Fin L) (z : ℝ) (A : One d) :
    Commute (eB2 α (auxHom (Fin d) _ A)) (stopped Q i m X z) := by
  let j := i + (m : Fin L)
  have he := away Q (last_fresh i hm) X z A
  have h₁ := congrArg (eB2 α) (exchangeAt_reverse j A)
  have h₂ := congrArg (eB2 α) (exchangeAt_move j A)
  simp only [map_mul] at h₁ h₂
  rw [stopped,Ad,← eB2_conjTranspose,exchangeAt_star]
  change _ * (_ * _ * _) = _ * _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁,Matrix.mul_assoc _ (eB2 α (siteHom _ _ _)),
    he.eq,Matrix.mul_assoc _ (eB2 α (exchangeAt _)),h₂]
  simp only [Matrix.mul_assoc]
  rfl

lemma stopped_away (hj : j ∉ segment i (m+1)) (X : ℝ → PairM α (Fin d))
    (z : ℝ) (A : One d) :
    Commute (eB2 α (siteHom (Fin d) _ (loc j A))) (stopped Q i m X z) := by
  rw [segment_end,List.mem_cons,not_or] at hj
  have he : Commute (siteHom (Fin d) _ (loc j A)) (exchangeAt (i+(m:Fin L))) :=
    commute_siteHom_thA (fun a b => loc_comm hj.1 A (eu a b)) _
  rw [stopped,Ad,← eB2_conjTranspose,exchangeAt_star]
  exact ((he.map _).mul_right (away Q hj.2 _ _ _)).mul_right (he.map _)

lemma stopped_comm (hj : j ∉ segment i (m+1)) (hm : m < L)
    (X : ℝ → PairM α (Fin d)) (z : ℝ) (W : Two d) :
    Commute (eB2 α (thA j W)) (stopped Q i m X z) := by
  rw [sum_two W]
  simp only [map_sum,map_smul,thA_kron,map_mul]
  refine Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ => ?_
  exact ((stopped_free Q hm _ _ _ _).mul_left (stopped_away Q hj _ _ _)).smul_left _

end Probe
end Kpz.Yangian.Cells
