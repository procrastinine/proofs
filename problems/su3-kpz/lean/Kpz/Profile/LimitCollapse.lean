import Kpz.Profile.LimitStacking
import Kpz.Profile.LimitCrossing

/-!
# The exact cut inner products

An auxiliary unitary acts trivially on site observables. After both
rows have transported their charges this observation allows the
interchange unitary to be inserted before passing to the tracial
limit. The single-list norm does not require an interchange.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {d : ℕ} [NeZero d]


lemma Approaches.auxiliary_conjugation {X : Family α d} {v : Hs d}
    (hx : Approaches X v) {W : Matrix α α ℂ} (hw : Wᴴ * W = 1) :
    Approaches (fun n => (auxHom α (Cfg d n) W)ᴴ * X n * auxHom α (Cfg d n) W) v := by
  apply hx.conj (U := fun n => auxHom α (Cfg d n) W)
  · intro n
    rw [conjTranspose_auxHom,← map_mul,mul_eq_one_comm.mp hw,map_one]
  refine ⟨hx.support,?_⟩
  have he (n : ℕ) : (auxHom α (Cfg d n) W)ᴴ * project α n v * auxHom α (Cfg d n) W =
      project α n v := by
    rw [project,Matrix.mul_assoc,← aux_site_comm,← Matrix.mul_assoc,conjTranspose_auxHom,
      ← map_mul,hw,map_one,Matrix.one_mul]
  simp only [he,sub_self,normalizedHS,hn,map_zero,norm_zero,zero_div]
  exact tendsto_const_nhds

variable [Nonempty α] {q : Matrix (Fin d) (Fin d) ℂ}
  {T T' : Hs d →L[ℂ] Hs d} {b b' : Hs d}
  {Q Q' W : Matrix α α ℂ} {U V : Family α d}

theorem Boundary.self (h : Boundary q T b Q U) : ⟪b,b⟫_ℂ = tauA (Q * Q) := by
  apply tendsto_nhds_unique (h.charge.pair_limit h.charge)
  refine tendsto_const_nhds.congr fun n => ?_
  rw [conjugate_pair (h.unit n),conjTranspose_auxHom,h.herm,← map_mul,trace_auxiliary]

theorem Boundary.mixed (h : Boundary q T b Q U) (h' : Boundary q T' b' Q' V)
    (hw : Wᴴ * W = 1)
    (hc : ∀ n, Commute (U n) (auxHom α (Cfg d n) Q'))
    (hc' : ∀ n, Commute (V n) (auxHom α (Cfg d n) Q))
    (he : ∀ n, auxHom α (Cfg d n) W * (U n * V n) =
        (V n * U n) * auxHom α (Cfg d n) W) :
    ⟪b,b'⟫_ℂ = tauA (Wᴴ * Q * W * Q') := by
  apply tendsto_nhds_unique ((h.charge.auxiliary_conjugation hw).pair_limit h'.charge)
  refine tendsto_const_nhds.congr fun n => ?_
  have ha : (auxHom α (Cfg d n) Q)ᴴ = auxHom α (Cfg d n) Q := by
    rw [conjTranspose_auxHom,h.herm]
  rw [crossed_trace (h.unit n) (h'.unit n) (he n) ha (hc' n) (hc n),
    conjTranspose_auxHom,← map_mul,← map_mul,← map_mul,trace_auxiliary]

end Kpz.Profile.Cut
