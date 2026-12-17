import Kpz.YangianBoundary.Propagate

/-!
# Exact locality at a given Taylor order

As soon as there are more ordinary gates than derivatives, one
ordinary gate can be frozen at the regular swap. The resulting
operator commutes with all earlier fresh gates. Additional spectral
parameters are allowed anywhere in the word.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    {p : Fin L} {f : ℝ → ChainOp d L} {n : ℕ}

lemma propagates {l : Word p} (hl : (nodes l).Nodup) (hf : Smooth f)
    (ha : ∀ i ∈ nodes l, avoids d i f) (hn : n < ordinary l) :
    ∃ g, Smooth g ∧ Same n (carry Q l f) g ∧ avoids d p g ∧
      ∀ i ∉ nodes l, i ≠ p → avoids d i f → avoids d i g := by
  induction l generalizing n with
  | nil => simp [ordinary] at hn
  | cons a l ih =>
    have e : nodes (a::l) = a.site :: nodes l := rfl
    rw [e, List.nodup_cons] at hl
    rw [e] at ha
    rw [ordinary] at hn
    have hr := fun {k : ℕ} (hk : k < ordinary l) =>
      ih hl.2 (fun i hi => ha i (List.mem_cons_of_mem _ hi)) hk
    have ht := smooth_carry Q l hf
    have hs := carry_away Q a.fresh.symm hl.1 (ha _ List.mem_cons_self)
    by_cases h₀ : a.shift = 0
    · let g (t : ℝ) := gate Q a 0 * carry Q l f t * (gate Q a 0)ᴴ
      refine ⟨g,(contDiff_const.mul ht).mul contDiff_const, ?_,erase Q h₀ hs,?_⟩
      · rw [funext (carry_cons Q a l)]
        cases n with
        | zero => exact Same.zero rfl
        | succ n =>
          rw [ite_eq_left h₀] at hn
          obtain ⟨b,hb,he,hp,hw⟩ := hr (k := n) (by omega)
          have hw' := hw _ hl.1 a.fresh.symm (ha _ List.mem_cons_self)
          have he' (u t : ℝ) : gate Q a u * b t * (gate Q a u)ᴴ = b t := by
            have h := commute_pair a.fresh (hp t) (hw' t) (Q.R (u-a.shift))
            rw [← show b t * gate Q a u = gate Q a u * b t from h.eq,mul_assoc,
              (gate_unitary Q a u).2,mul_one]
          exact he.freeze ht hb (smooth_gate Q a) (smooth_star (smooth_gate Q a))
            (fun t => (he' t t).trans (he' 0 t).symm)
      · intro i hi hip hd
        rw [e] at hi
        have hia : i ≠ a.site := fun h => hi (List.mem_cons.mpr (Or.inl h))
        have hu := carry_away Q hip (l := l) (fun h => hi (List.mem_cons_of_mem _ h)) hd
        intro t X
        have h : Commute (gate Q a 0) (loc i X) :=
          (loc_pair a.fresh hip hia X _).symm
        exact (h.mul_left (hu t X)).mul_left
          (comm_conjTranspose_of_unitary (gate_unitary Q a 0).2 h)
    · rw [ite_eq_right h₀,zero_add] at hn
      obtain ⟨g,hg,he,hp,hw⟩ := hr hn
      refine ⟨g,hg,?_,hp,?_⟩
      case refine_2 =>
        intro i hi
        rw [e] at hi
        exact hw i (fun h => hi (List.mem_cons_of_mem _ h))
      have hga := hw _ hl.1 a.fresh.symm (ha _ List.mem_cons_self)
      change Same n (carry Q ([a]++l) f) g
      rw [carry_append]
      have h : carry Q [a] g = g := carry_trivial Q hp (by simpa [nodes] using hga)
      exact (carry_same Q [a] he ht hg).trans (Same.of_eq fun t => congrFun h t)

theorem truncate {k l : Word p} (hl : (nodes (k++l)).Nodup) (hf : Smooth f)
    (ha : ∀ i ∈ nodes (k++l), avoids d i f) (hn : n < ordinary l) :
    Same n (carry Q (k++l) f) (carry Q l f) := by
  have e : nodes (k++l) = nodes k ++ nodes l := List.map_append
  rw [e,List.nodup_append'] at hl
  rw [e] at ha
  obtain ⟨g,hg,he,hp,hw⟩ := propagates Q hl.2.1 hf
    (fun i hi => ha i (List.mem_append_right _ hi)) hn
  have h : carry Q k g = g := by
    refine carry_trivial Q hp fun i hi => hw i (hl.2.2 hi) ?_ (ha _ (List.mem_append_left _ hi))
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact a.fresh.symm
  rw [carry_append]
  have he' := carry_same Q k he (smooth_carry Q l hf) hg
  rw [h] at he'
  exact he'.trans he.symm

end Kpz.Yangian.BoundaryRow
