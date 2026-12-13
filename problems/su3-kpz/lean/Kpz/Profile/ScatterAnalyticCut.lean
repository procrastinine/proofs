import Kpz.Profile.ScatterHolomorphicRLL
import Kpz.Profile.LimitPhysical

/-!
# Exact cut pairing through the analytic exchange

Place the two rows on separate rectangular registers.
The exchange through an interval leaves a trace involving only the
two auxiliary charges. Both exchange factors in this trace have
holomorphic continuations.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]

variable {κ β : Type} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

def rowLift (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix β β ℂ)
    (G : Gate ι d) (r : ℕ) := Cut.extend (Cfg d r) f G.Ug

lemma rowLift_eq (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix β β ℂ)
    (G : Gate ι d) (r : ℕ) :
    rowLift f G r = ((lI r).map fun j => thA j (Cut.extend (Fin d) f G.R)).prod := by
  simp only [rowLift, Gate.Ug, Gate.Rg, map_list_prod, List.map_map, Function.comp_def,
    Cut.extend_thA]

variable [Nonempty κ] [Nonempty β]

lemma rowLift_commutes (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix β β ℂ)
    (g : Matrix κ κ ℂ →ₐ[ℂ] Matrix β β ℂ)
    (h : ∀ A B, Commute (f A) (g B)) (G : Gate ι d) (Q : Matrix κ κ ℂ) (r : ℕ) :
    Commute (rowLift f G r) (auxHom β (Cfg d r) (g Q)) := by
  rw [rowLift_eq]
  apply Commute.symm
  refine commute_word fun j _ => Commute.symm ?_
  exact thA_commuting_aux (A := f.mapMatrix (flatten.symm G.R))
    (fun k l => h _ Q) j

lemma rowLift_exchange (G : Gate ι d) (H : Gate κ d) (W : Matrix (ι × κ) (ι × κ) ℂ)
    (he : let D := auxHom (ι × κ) (Fin d) W
          let A := Cut.extend (Fin d) (auxHom ι κ) G.R
          let B := Cut.extend (Fin d) (siteHom ι κ) H.R
          D * (A * B) = (B * A) * D) (r : ℕ) :
    let D := auxHom (ι × κ) (Cfg d r) W
    let U := rowLift (auxHom ι κ) G r
    let V := rowLift (siteHom ι κ) H r
    D * (U * V) = (V * U) * D := by
  let U (j : Fin r) := thA j (Cut.extend (Fin d) (auxHom ι κ) G.R)
  let V (j : Fin r) := thA j (Cut.extend (Fin d) (siteHom ι κ) H.R)
  have hc (i j : Fin r) (h : i ≠ j) : Commute (U i) (V j) :=
    thA_commuting (A := (auxHom ι κ).mapMatrix (flatten.symm G.R))
      (B := (siteHom ι κ).mapMatrix (flatten.symm H.R))
      (fun k l m n => aux_site_comm _ _) h
  dsimp only
  rw [rowLift_eq, rowLift_eq, zip_words U V hc (lI_nodup r),
    zip_words V U (fun i j h => (hc j i h.symm).symm) (lI_nodup r)]
  refine intertwine_word (fun j => ?_) (lI r)
  have h := congrArg (thA j) he
  simp only [map_mul, thA_aux] at h
  exact h

namespace RectangleModule

variable {n a s : ℕ} (R : RectangleModule ι d a s)
  (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  (ha₀ : 1 ≤ a) (ha : a < d)

lemma gate_interchange (u v : ℝ) :
    let D := auxHom (ι × ι) (Fin d) (R.spectralExchange ha₀ ha u v)
    let A := Cut.extend (Fin d) (auxHom ι ι) (R.realGate S hS ha.le ha₀ u).R
    let B := Cut.extend (Fin d) (siteHom ι ι) (R.realGate S hS ha.le ha₀ v).R
    D * (A * B) = (B * A) * D := by
  have h := (R.spectralExchange_factors ha₀ ha u v (by simp) 0).flatten_eq
  rw [map_mul, map_mul] at h
  dsimp only
  rw [R.realGate_R, R.realGate_R, R.rof, R.rof, map_smul, map_smul, Cut.extend_flatten,
    Cut.extend_flatten]
  have hf (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix (ι × ι) (ι × ι) ℂ) (v : ℂ) :
      f.mapMatrix (spectralFactor R.centered v 0) =
      spectralFactor (f.mapMatrix R.centered) v 0 := by
    rw [spectralFactor, spectralFactor, map_add, map_smul, map_one, map_smul]
  rw [hf, hf, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_smul, Matrix.smul_mul,
    mul_comm]
  exact congrArg (fun X => _ • X) h

def holomorphicPair (q : Matrix (Fin d) (Fin d) ℂ) (u v : ℂ) :=
  let Q := siteHom ι ι (R.action q)
  let t := exchangeParam u v
  tauA (R.stripMatrix ha₀ ha (-t) * Q * R.stripMatrix ha₀ ha t * Q)

theorem cut_pair {q : Matrix (Fin d) (Fin d) ℂ} (hq : q.IsHermitian)
    (ht : trace q = 0) (u v : ℝ) :
    ⟪(R.realGate S hS ha.le ha₀ u).bn (R.action q) 0,
      (R.realGate S hS ha.le ha₀ v).bn (R.action q) 0⟫_ℂ =
      R.holomorphicPair ha₀ ha q u v := by
  have hU := Cut.rectangle_boundary S hS R ha.le ha₀ u hq ht (auxHom ι ι) conjTranspose_auxHom
  have hV := Cut.rectangle_boundary S hS R ha.le ha₀ v hq ht (siteHom ι ι) conjTranspose_siteHom
  have h := hU.mixed hV (R.spectralExchange_unitary ha₀ ha u v)
    (rowLift_commutes _ _ (fun A B => aux_site_comm A B) _ _)
    (rowLift_commutes _ _ (fun A B => (aux_site_comm B A).symm) _ _)
    (rowLift_exchange _ _ _ (R.gate_interchange S hS ha₀ ha u v))
  rw [R.spectralExchange_charge] at h
  exact h

end RectangleModule

end Kpz.Profile.Scatter
