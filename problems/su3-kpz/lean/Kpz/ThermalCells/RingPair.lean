import Kpz.ThermalCells.Comparison
import Kpz.ThermalCells.Rotation
import Kpz.YangianEnergy.Counted
import Kpz.ThermalState.ChainLimit

/-!
# Relative positions in a two-time ring correlation

Translation invariance removes one sum exactly. For each relative
displacement we choose a cut leaving both insertions a fixed
fraction of the circumference away from either end.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalTransport
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

variable {d n m o r : ℕ} [NeZero d] {h : Two d} {hh : hᴴ = h} {β t : ℝ}

variable {L : ℕ} [NeZero L]

def separation (L : ℕ) : Fin L ↪ ℤ where
  toFun k := if 2*k.val < L then (k.val:ℤ) else (k.val:ℤ) - L
  inj' := by
    intro i j h
    dsimp only at h
    split_ifs at h <;> omega

omit [NeZero L] in
theorem outside {x : ℤ} (hx : x ∉ univ.map (separation L)) : L ≤ 2*x.natAbs := by
  by_contra h
  by_cases hp : 0 ≤ x
  · let k : Fin L := ⟨x.toNat,by omega⟩
    refine hx (mem_map.mpr ⟨k,mem_univ _,?_⟩)
    change (if 2*k.val < L then (k.val:ℤ) else (k.val:ℤ) - L) = x
    dsimp only [k]
    split <;> omega
  let k : Fin L := ⟨((L:ℤ)+x).toNat,by omega⟩
  refine hx (mem_map.mpr ⟨k,mem_univ _,?_⟩)
  change (if 2*k.val < L then (k.val:ℤ) else (k.val:ℤ) - L) = x
  dsimp only [k]
  split <;> omega

theorem interior (hn : 64 ≤ n+1) (k : Fin (n+1)) :
    ∃ a b : Fin n, k + a.castSucc = b.castSucc ∧
      (b.val:ℤ)-a.val = separation (n+1) k ∧
      4*((n+1)/64)+4 ≤ a.val ∧ 4*((n+1)/64)+4 ≤ b.val ∧
      a.val+(4*((n+1)/64)+4) ≤ n ∧ b.val+(4*((n+1)/64)+4) ≤ n := by
  let p := 4*((n+1)/64)+4
  let x := separation (n+1) k
  have hx : x = if 2*k.val < n+1 then (k.val:ℤ) else (k.val:ℤ) - (n+1:ℕ) := rfl
  have hb : 2*x.natAbs ≤ n+1 := by rw [hx]; split <;> omega
  let a : Fin n := ⟨p+(-x).toNat, by unfold p; omega⟩
  let b : Fin n := ⟨p+x.toNat, by unfold p; omega⟩
  refine ⟨a,b,?_,?_,?_,?_,?_,?_⟩
  · apply Fin.ext
    rw [Fin.val_add_eq_ite,Fin.val_castSucc,Fin.val_castSucc]
    simp only [a,b,p]
    split_ifs at * <;> omega
  · change (b.val:ℤ)-a.val = x
    simp only [a,b]
    omega
  all_goals simp only [a,b,p]; omega

def ringPair (hL : 4 ≤ L) (h X W : Two d) (β t : ℝ) (a b : Fin L) :=
  connected (hamiltonian hL h) β (link hL X a) (evo (hamiltonian hL h) t (link hL W b))

def extensive (hL : 4 ≤ L) (h X W : Two d) (β t : ℝ) :=
  connected (hamiltonian hL h) β (hamiltonian hL X)
    (evo (hamiltonian hL h) t (hamiltonian hL W)) / (L:ℂ)

omit [NeZero d] in
theorem ringPair_add (hL : 4 ≤ L) (h X W : Two d) (β t : ℝ) (a b k : Fin L) :
    ringPair hL h X W β t a b = ringPair hL h X W β t (a+k) (b+k) := by
  unfold ringPair connected
  rw [← gibbs_change (rotate d k),← gibbs_change (rotate d k) (hamiltonian hL h)
    (link hL X a),← gibbs_change (rotate d k) (hamiltonian hL h)
    (evo (hamiltonian hL h) t (link hL W b))]
  rw [product_change,evo_change,rotate_hamiltonian,rotate_link,rotate_link]

omit [NeZero d] in
theorem extensive_eq (hL : 4 ≤ L) (h X W : Two d) (β t : ℝ) :
    extensive hL h X W β t = ∑ k, ringPair hL h X W β t 0 k := by
  let H := hamiltonian hL h
  have he : evo H t (hamiltonian hL W) = ∑ j, evo H t (link hL W j) := by
    rw [hamiltonian,evo,Finset.mul_sum,Finset.sum_mul]
    rfl
  have hs (a : Fin L) : connected H β (link hL X a) (evo H t (hamiltonian hL W)) =
      ∑ k, ringPair hL h X W β t 0 k := by
    rw [he,connected_sum_right]
    symm
    exact Fintype.sum_equiv (Equiv.addRight a) _ _
      (fun k => by rw [ringPair_add hL h X W β t 0 k a,zero_add]; rfl)
  change connected H β (∑ a, link hL X a) (evo H t (hamiltonian hL W)) / _ = _
  rw [connected_sum_left,sum_congr rfl (fun a _ => hs a),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne L)]

namespace Comparison

variable (D : Comparison hh β)

theorem centered_error (G : GibbsLimit (openBond hh) β) (X W : Two d)
    (hx : Xᴴ = X) (hn : 64 ≤ n+1) (k : Fin (n+1))
    (ht : 0 ≤ t) (hv : speedFor D.K*t ≤ ((n+1)/64:ℕ)) :
    ‖ringPair (by omega : 4 ≤ n+1) h X W β t 0 k -
      G.bondPair X W t (separation (n+1) k)‖ ≤
        2*((4+3*D.C)*‖toCfg X‖*‖toCfg W‖)*D.ρ^((n+1)/64) := by
  obtain ⟨a,b,he,hs,ha,hb,ha',hb'⟩ := interior hn k
  rw [ringPair_add _ _ _ _ _ _ _ _ a.castSucc,zero_add,he,← hs]
  exact D.measurement_error G _ X W hx a b ha hb ha' hb' ht hv

end Comparison
end Kpz.Yangian.Periodic
