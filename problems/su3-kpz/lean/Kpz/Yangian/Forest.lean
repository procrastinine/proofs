import Kpz.Yangian.TensorGraph

/-!
# Existence of regular rational interactions on a forest

Integrating an antisymmetric increment on a tree gives labels with
the prescribed differences. The same argument will produce scattering
phases by using a multiplicative group. Irreducibility of the site
already gives connectedness for the tensor-product graph.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

section Paths

variable {J A : Type*} {Γ : SimpleGraph J} [AddCommGroup A]

def pathSum (w : J → J → A) : {x y : J} → Γ.Walk x y → A
  | _, _, .nil => 0
  | x, _, .cons (v := z) _ p => w x z + pathSum w p

lemma pathSum_concat (w : J → J → A) {x y z : J} (p : Γ.Walk x y)
    (e : Γ.Adj y z) : pathSum w (p.concat e) = pathSum w p + w y z := by
  induction p with
  | nil => simp [pathSum, SimpleGraph.Walk.concat_nil]
  | cons h p ih => simp only [SimpleGraph.Walk.concat_cons, pathSum, ih, add_assoc]

/-- On a tree there is a potential for every antisymmetric edge weight. -/
theorem integrate_edges (hc : Γ.Preconnected) (ha : Γ.IsAcyclic)
    (w : J → J → A) (hw : ∀ ⦃i j⦄, Γ.Adj i j → w i j = - w j i) (root : J) :
    ∃ f : J → A, f root = 0 ∧ ∀ ⦃i j⦄, Γ.Adj i j → f j - f i = w i j := by
  classical
  let p (i : J) : Γ.Path root i := (hc root i).some.toPath
  let f (i : J) := pathSum w (p i).val
  refine ⟨fun i => f i - f root, sub_self _, ?_⟩
  intro i j he
  rw [sub_sub_sub_cancel_right]
  by_cases hm : i ∈ (p j).val.support
  · have hp := ha.path_concat (p i).property (p j).property he hm
    unfold f
    rw [hp, pathSum_concat]
    abel
  · have hn := ha.mem_support_of_ne_mem_support_of_adj_of_isPath
      (p i).property (p j).property he hm
    have hp := ha.path_concat (p j).property (p i).property he.symm hn
    unfold f
    rw [hp, pathSum_concat, hw he]
    abel

end Paths

namespace TensorSquare

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {J : Type*} [Fintype J] (S : TensorSquare V J)

include S in
lemma nonempty (hd : 2 ≤ d) : Nonempty J := by
  have : NeZero d := ⟨by omega⟩
  by_contra! h
  have hs := S.complete
  simp at hs

lemma connected (hd : 2 ≤ d) : S.graph.Connected := by
  have := S.nonempty hd
  exact ⟨S.preconnected⟩

/-- The edge rule always has solutions on a forest with nonzero gaps. -/
theorem forest_labels (ha : S.graph.IsAcyclic)
    (hc : ∀ ⦃j k⦄, S.graph.Adj j k → S.C j ≠ S.C k) (κ : ℝ) (root : J) :
    ∃ η : J → ℝ, η root = 0 ∧ S.Rule η κ := by
  let w (j k : J) := κ / (S.C k - S.C j)
  have hw : ∀ ⦃j k⦄, S.graph.Adj j k → w j k = - w k j := by
    intro j k _
    simp only [w, ← div_neg, neg_sub]
  obtain ⟨η, hη, he⟩ := integrate_edges S.preconnected ha w hw root
  exact ⟨η, hη, fun _ _ e => ⟨hc e, he e.symm⟩⟩

/-- Nonzero coefficient excludes all scalar bonds, including the
possibility that the graph has no edges. -/
theorem nonscalar (hd : 2 ≤ d) {η : J → ℝ} {κ : ℝ} (hκ : κ ≠ 0)
    (hr : S.Rule η κ) (z : ℂ) : S.bond η ≠ z • 1 := by
  let a : Fin N := ⟨0, (fundSetting G V hd).N_pos⟩
  let v : Fin N → ℝ := Pi.single a 1
  have hv : v ≠ 0 := by
    intro h
    have ha := congrFun h a
    simp [v] at ha
  have hpos := V.cT_pos ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  exact (S.rule_test hr v).nonscalar (V.act_ne_zero hpos v hv) (V.trace_act v)
    (div_ne_zero hκ (by norm_num)) z

/-- Existence and uniqueness with a fixed normalization at a chosen root.
The resulting Hermitian interaction passes the test in every direction. -/
theorem forest (hd : 2 ≤ d) (ha : S.graph.IsAcyclic)
    (hc : ∀ ⦃j k⦄, S.graph.Adj j k → S.C j ≠ S.C k) {κ : ℝ} (hκ : κ ≠ 0) (root : J) :
    ∃! η : J → ℝ, η root = 0 ∧ S.Rule η κ ∧
      (S.bond η)ᴴ = S.bond η ∧ Invariant V (S.bond η) ∧
      (∀ z : ℂ, S.bond η ≠ z • 1) ∧
      (∀ v, Test V (S.bond η) (κ/4) (V.act v)) := by
  obtain ⟨η, hη, hr⟩ := S.forest_labels ha hc κ root
  refine ⟨η, ⟨hη, hr, S.bond_herm η, S.bond_inv η, S.nonscalar hd hκ hr, S.rule_test hr⟩, ?_⟩
  rintro η' ⟨hη', hr', _⟩
  obtain ⟨z,hz⟩ := S.unique_labels hr' hr
  have h0 : z = 0 := by simpa [hη', hη] using (hz root).symm
  funext j
  simpa only [h0, add_zero] using hz j

end TensorSquare

end Kpz.Yangian
