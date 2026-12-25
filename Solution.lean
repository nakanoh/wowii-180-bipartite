/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

/-!
# Written on the Wall II - Conjecture 180 (Bipartite & Tree Variants) — Solution

Complete, unconditional Lean 4 + Mathlib (`v4.36.0`) proof of the declarations in
`Challenge.lean`, with zero `sorry` and zero `native_decide`.
Shared definitions match `FormalConjecturesForMathlib` verbatim.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `distEven G v` counts the vertices at even distance from `v` in `G`. This is
DeLaVina's `dist_even(v)` invariant appearing in several WOWII conjectures.
Distance zero is even, so `v` itself is always counted. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture180

open SimpleGraph Finset

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- In a connected 2-colored graph, the parity of `G.dist u v` agrees with color equality. -/
lemma even_dist_iff_color_eq
    (G : SimpleGraph α) (hconn : G.Connected)
    (c : α → Bool) (hc : ∀ {u v}, G.Adj u v → c u ≠ c v) (u v : α) :
    Even (G.dist u v) ↔ c u = c v := by
  have walk_parity : ∀ {x y : α} (p : G.Walk x y), Even p.length ↔ c x = c y := by
    intro x y p
    induction p with
    | nil => simp
    | @cons a b d hab p ih =>
      have hne := hc hab
      simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
      cases ha : c a <;> cases hb : c b <;> cases hd : c d <;> simp_all
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [← hp]
  exact walk_parity p

omit [DecidableEq α] in
/-- In a connected bipartite graph `G` with coloring `c : α → Bool`,
    `distEven G v` equals `|{w | c w = c v}|`. -/
lemma distEven_eq_part_card
    (G : SimpleGraph α) (hconn : G.Connected)
    (c : α → Bool) (hc : ∀ {u v}, G.Adj u v → c u ≠ c v) (v : α) :
    distEven G v = (Finset.univ.filter fun w => c w = c v).card := by
  classical
  unfold distEven
  congr 1
  ext w
  simp [even_dist_iff_color_eq G hconn c hc v w, eq_comm]

omit [DecidableEq α] in
/-- For a bipartite graph `G`, `b G = Fintype.card α`. -/
lemma b_eq_card_of_isBipartite
    (G : SimpleGraph α) (hbip : G.IsBipartite) :
    b G = (Fintype.card α : ℝ) := by
  unfold b largestInducedBipartiteSubgraphSize
  norm_cast
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      obtain ⟨col⟩ := hbip
      exact ⟨Coloring.mk (fun v => col v.1) fun huv => col.valid huv⟩
    · rintro n ⟨s, _, rfl⟩
      exact s.card_le_univ
  · apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
    · refine ⟨Finset.univ, ?_, Finset.card_univ⟩
      obtain ⟨col⟩ := hbip
      exact ⟨Coloring.mk (fun v => col v.1) fun huv => col.valid huv⟩

/-- In a connected graph `T` on at least 3 vertices, no two leaves (degree-1 vertices) are adjacent. -/
lemma no_adj_leaves_of_card_ge_three
    (T : SimpleGraph α) [DecidableRel T.Adj]
    (hconn : T.Connected) (hcard : 3 ≤ Fintype.card α)
    {u v : α} (hu : T.degree u = 1) (hv : T.degree v = 1) :
    ¬ T.Adj u v := by
  intro huv
  have hnu : T.neighborFinset u = {v} := by
    have hmem : v ∈ T.neighborFinset u := (T.mem_neighborFinset u v).mpr huv
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun w hw => by
      have hcard1 : (T.neighborFinset u).card = 1 := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hu
      exact Finset.card_le_one.mp hcard1.le _ hw _ hmem⟩
  have hnv : T.neighborFinset v = {u} := by
    have hmem : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr huv.symm
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun w hw => by
      have hcard1 : (T.neighborFinset v).card = 1 := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hv
      exact Finset.card_le_one.mp hcard1.le _ hw _ hmem⟩
  have hex : ∃ w : α, w ≠ u ∧ w ≠ v := by
    have hsub : ({u, v} : Finset α).card < (Finset.univ : Finset α).card := by
      have hle : ({u, v} : Finset α).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ]
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hwu, hwv⟩ := hex
  obtain ⟨p⟩ := hconn u w
  have hstay : ∀ {z w' : α} (q : T.Walk z w'), w' ≠ u → w' ≠ v → (z = u ∨ z = v) → False := by
    intro z w' q
    induction q with
    | nil => intro h1 h2 hz; rcases hz with rfl | rfl <;> contradiction
    | @cons a b _ hab _ ih =>
      intro h1 h2 hz
      apply ih h1 h2
      rcases hz with ha | ha
      · right
        have hb : b ∈ T.neighborFinset u := (T.mem_neighborFinset u b).mpr (ha ▸ hab)
        rw [hnu, Finset.mem_singleton] at hb; exact hb
      · left
        have hb : b ∈ T.neighborFinset v := (T.mem_neighborFinset v b).mpr (ha ▸ hab)
        rw [hnv, Finset.mem_singleton] at hb; exact hb
  exact hstay p hwu hwv (Or.inl rfl)

omit [DecidableEq α] in
/-- Every finite tree on at least 2 vertices has at least one leaf (degree-1 vertex). -/
lemma exists_leaf_of_isTree
    (T : SimpleGraph α) [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card α) :
    ∃ u : α, T.degree u = 1 := by
  have hsum : ∑ v : α, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedg : T.edgeFinset.card + 1 = Fintype.card α := hT.card_edgeFinset
  have hpos : ∀ v : α, 1 ≤ T.degree v := by
    intro v
    have hlt : ({v} : Finset α).card < (Finset.univ : Finset α).card := by
      simp only [Finset.card_singleton, Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_singleton] at hw
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ x _ hvx _ =>
      have hx : x ∈ T.neighborFinset v := (T.mem_neighborFinset v x).mpr hvx
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨x, hx⟩
  by_contra hall
  push Not at hall
  have hge2 : ∀ v : α, 2 ≤ T.degree v := fun v => by
    have h1 := hpos v
    have hne := hall v
    omega
  have hsum_ge : 2 * Fintype.card α ≤ ∑ v : α, T.degree v := by
    calc 2 * Fintype.card α = ∑ _v : α, 2 := by simp [mul_comm]
      _ ≤ ∑ v : α, T.degree v := Finset.sum_le_sum fun v _ => hge2 v
  omega

/-- Forest neighborhood bound: if `S` is a nonempty independent set of internal vertices
    (`degree ≥ 2`) in a finite tree `T`, then `S.card + 1 ≤ (N_T(S)).card`. -/
lemma forest_neighbor_card_ge
    (T : SimpleGraph α) [DecidableRel T.Adj]
    (hT : T.IsTree) (S : Finset α) (hSne : S.Nonempty)
    (hSindep : ∀ u ∈ S, ∀ v ∈ S, ¬ T.Adj u v)
    (hSdeg : ∀ u ∈ S, 2 ≤ T.degree u) :
    let N := S.biUnion fun u => T.neighborFinset u
    S.card + 1 ≤ N.card := by
  intro N
  classical
  have hdisj : Disjoint S N := by
    rw [Finset.disjoint_left]
    intro v hvS hvN
    rw [Finset.mem_biUnion] at hvN
    obtain ⟨u, huS, huv⟩ := hvN
    exact hSindep u huS v hvS ((T.mem_neighborFinset u v).mp huv)
  let Vset : Set α := ((S ∪ N : Finset α) : Set α)
  let H : SimpleGraph Vset := T.induce Vset
  have hH_acyc : H.IsAcyclic :=
    SimpleGraph.IsAcyclic.comap (SimpleGraph.Embedding.induce Vset).toHom Subtype.val_injective hT.isAcyclic
  have hV_nonempty : Nonempty Vset := by
    obtain ⟨u, hu⟩ := hSne
    exact ⟨⟨u, Finset.mem_union_left N hu⟩⟩
  -- Extend the acyclic graph H to a spanning tree F on the complete graph ⊤ on Vset.
  have htop_conn : (⊤ : SimpleGraph Vset).Connected := connected_top
  obtain ⟨F, hHleF, _, hFtree⟩ :=
    htop_conn.exists_isTree_le_of_le_of_isAcyclic (le_top : H ≤ ⊤) hH_acyc
  have hE_le_F : H.edgeFinset.card ≤ F.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hHleF)
  have hF_card : F.edgeFinset.card + 1 = Fintype.card Vset := hFtree.card_edgeFinset
  have hVcard : Fintype.card Vset = S.card + N.card := by
    change Fintype.card {x // x ∈ S ∪ N} = S.card + N.card
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
  -- Every vertex u ∈ S contributes deg_T(u) ≥ 2 distinct edges to H (between S and N).
  have hE_ge : 2 * S.card ≤ H.edgeFinset.card := by
    let pairs := S.sigma fun u => T.neighborFinset u
    have hcards : pairs.card = ∑ u ∈ S, T.degree u := by
      simp [pairs, SimpleGraph.card_neighborFinset_eq_degree]
    have hsum_ge : 2 * S.card ≤ ∑ u ∈ S, T.degree u := by
      calc 2 * S.card = ∑ _u ∈ S, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ S, T.degree u := Finset.sum_le_sum hSdeg
    have hcard_le : pairs.card ≤ H.edgeFinset.card := by
      refine Finset.card_le_card_of_injOn
        (fun p => if hp : p.1 ∈ S ∧ p.2 ∈ T.neighborFinset p.1 then
            s(⟨p.1, Finset.mem_union_left N hp.1⟩,
              ⟨p.2, Finset.mem_union_right S (Finset.mem_biUnion.mpr ⟨p.1, hp.1, hp.2⟩)⟩)
          else s(⟨hSne.choose, Finset.mem_union_left N hSne.choose_spec⟩,
                 ⟨hSne.choose, Finset.mem_union_left N hSne.choose_spec⟩)) ?_ ?_
      · intro p hp
        have hp' : p.1 ∈ S ∧ p.2 ∈ T.neighborFinset p.1 := Finset.mem_sigma.mp hp
        simp only [dite_eq_left hp', Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        exact (T.mem_neighborFinset p.1 p.2).mp hp'.2
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' : p₁.1 ∈ S ∧ p₁.2 ∈ T.neighborFinset p₁.1 := Finset.mem_sigma.mp hp₁
        have hp₂' : p₂.1 ∈ S ∧ p₂.2 ∈ T.neighborFinset p₂.1 := Finset.mem_sigma.mp hp₂
        simp only [dite_eq_left hp₁', dite_eq_left hp₂'] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Sigma.ext (congrArg Subtype.val h1) (heq_of_eq (congrArg Subtype.val h2))
        · exfalso
          have hu1 : p₁.1 ∈ S := hp₁'.1
          have hv2 : p₂.2 ∈ N := Finset.mem_biUnion.mpr ⟨p₂.1, hp₂'.1, hp₂'.2⟩
          have he : p₁.1 = p₂.2 := congrArg Subtype.val h1
          rw [he] at hu1
          exact Finset.disjoint_left.mp hdisj hu1 hv2
    omega
  omega

/-- Leaf-absorption swap lemma for `n ≥ 3`: given any independent set `I` in a finite tree `T`,
    there exists an independent set `I'` containing all leaves of `T` with `I.card ≤ I'.card`. -/
lemma exists_leaf_absorbing_indep
    (T : SimpleGraph α) [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card α)
    (I : Finset α) (hI : T.IsIndepSet (I : Set α)) :
    let L := Finset.univ.filter fun v => T.degree v = 1
    ∃ I' : Finset α, T.IsIndepSet (I' : Set α) ∧ L ⊆ I' ∧ I.card ≤ I'.card := by
  intro L
  have aux : ∀ k (J : Finset α), (L \ J).card = k → T.IsIndepSet (J : Set α) →
      ∃ I' : Finset α, T.IsIndepSet (I' : Set α) ∧ L ⊆ I' ∧ J.card ≤ I'.card := by
    intro k
    induction k with
    | zero =>
      intro J hzero hJ
      exact ⟨J, hJ, Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero), le_rfl⟩
    | succ k ih =>
      intro J hcardJ hJ
      have hne : (L \ J).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne
      rw [Finset.mem_sdiff] at hu
      obtain ⟨huL, hunJ⟩ := hu
      have hdegu : T.degree u = 1 := (Finset.mem_filter.mp huL).2
      have hnu_card : (T.neighborFinset u).card = 1 := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdegu
      obtain ⟨w, hnw⟩ := Finset.card_eq_one.mp hnu_card
      have huw : T.Adj u w := (T.mem_neighborFinset u w).mp (by simp [hnw])
      have huniq : ∀ x, T.Adj u x → x = w := fun x hux => by
        have hx : x ∈ T.neighborFinset u := (T.mem_neighborFinset u x).mpr hux
        simpa [hnw] using hx
      have hnwL : w ∉ L := fun hwL =>
        no_adj_leaves_of_card_ge_three T hT.connected hcard hdegu (Finset.mem_filter.mp hwL).2 huw
      by_cases hwJ : w ∈ J
      · -- Swap w out and u in: J' = insert u (J.erase w)
        let J' := insert u (J.erase w)
        have hJ'_indep : T.IsIndepSet (J' : Set α) := by
          intro a ha b hb hne_ab hadj
          simp only [J', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
            Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | ⟨haJ, haw⟩ <;> rcases hb with rfl | ⟨hbJ, hbw⟩
          · exact hne_ab rfl
          · exact hbw (huniq b hadj)
          · exact haw (huniq a hadj.symm)
          · exact hJ haJ hbJ hne_ab hadj
        have hcard_eq : J'.card = J.card := by
          have hun_er : u ∉ J.erase w := fun h => hunJ (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hun_er, Finset.card_erase_of_mem hwJ]
          have hpos : 1 ≤ J.card := Finset.card_pos.mpr ⟨w, hwJ⟩
          omega
        have hsdiff_eq : L \ J' = (L \ J).erase u := by
          ext x
          simp only [J', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          constructor
          · rintro ⟨hxL, hxu, hx⟩
            refine ⟨hxu, hxL, fun hxJ => ?_⟩
            have : x = w := by by_contra hxw; exact hx hxw hxJ
            exact hnwL (this ▸ hxL)
          · rintro ⟨hxu, hxL, hxnJ⟩
            exact ⟨hxL, hxu, fun _ hxJ => hxnJ hxJ⟩
        have hk' : (L \ J').card = k := by
          rw [hsdiff_eq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨huL, hunJ⟩)]
          omega
        obtain ⟨I', hI'1, hI'2, hI'3⟩ := ih J' hk' hJ'_indep
        exact ⟨I', hI'1, hI'2, hcard_eq ▸ hI'3⟩
      · -- Just insert u into J
        let J' := insert u J
        have hJ'_indep : T.IsIndepSet (J' : Set α) := by
          intro a ha b hb hne_ab hadj
          simp only [J', Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | haJ <;> rcases hb with rfl | hbJ
          · exact hne_ab rfl
          · exact hwJ (huniq b hadj ▸ hbJ)
          · exact hwJ (huniq a hadj.symm ▸ haJ)
          · exact hJ haJ hbJ hne_ab hadj
        have hJ_le : J.card ≤ J'.card := Finset.card_le_card (Finset.subset_insert u J)
        have hsdiff_eq : L \ J' = (L \ J).erase u := by
          ext x; simp [J', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have hk' : (L \ J').card = k := by
          rw [hsdiff_eq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨huL, hunJ⟩)]
          omega
        obtain ⟨I', hI'1, hI'2, hI'3⟩ := ih J' hk' hJ'_indep
        exact ⟨I', hI'1, hI'2, hJ_le.trans hI'3⟩
  exact aux (L \ I).card I rfl hI

end Helpers

section MainTheorems

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- **WOWII Conjecture 180 holds unconditionally for every finite connected bipartite graph
    on at least two vertices.**

    Handles `Fintype.card α = 2` (`K₂`) directly (`1 + 1 + 1 ≤ 2 + 2`) so that
    `exists_leaf_absorbing_indep` is only invoked when `3 ≤ Fintype.card α`. -/
theorem conjecture180.variants.isBipartite
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hbip : G.IsBipartite) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G := by
  intro maxDistEven
  have hconn := h
  classical
  have hcard_ge2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
  -- Obtain a spanning tree T of G (exists since G is connected).
  obtain ⟨T, hT_span, hT_tree⟩ := hconn.exists_isTree_le
  -- Extract proper 2-coloring c : α → Bool of G (and orient so |A| ≥ |B|).
  obtain ⟨col0⟩ := hbip
  let c0 : α → Bool := fun v => decide (col0 v = 1)
  have hc0 : ∀ {u v}, G.Adj u v → c0 u ≠ c0 v := by
    intro u v huv
    have hne := col0.valid huv
    simp only [c0, ne_eq, decide_eq_decide]
    revert hne; generalize col0 u = a; generalize col0 v = b; fin_cases a <;> fin_cases b <;> simp
  let c : α → Bool :=
    if (Finset.univ.filter fun v => c0 v = false).card ≥
       (Finset.univ.filter fun v => c0 v = true).card
    then c0 else fun v => !c0 v
  have hc : ∀ {u v}, G.Adj u v → c u ≠ c v := by
    intro u v huv
    dsimp only [c]
    split_ifs
    · exact hc0 huv
    · intro heq; exact hc0 huv (by cases h1 : c0 u <;> cases h2 : c0 v <;> simp_all)
  let A : Finset α := Finset.univ.filter fun v => c v = false
  let B : Finset α := Finset.univ.filter fun v => c v = true
  have hAB_sum : A.card + B.card = Fintype.card α := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro v hA hB
      have h1 := (Finset.mem_filter.mp hA).2
      have h2 := (Finset.mem_filter.mp hB).2
      rw [h1] at h2; cases h2
    have hunion : A ∪ B = Finset.univ := by
      ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases c v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hB_le_A : B.card ≤ A.card := by
    dsimp only [A, B, c]
    split_ifs with hge
    · exact hge
    · have hf : (Finset.univ.filter fun v => (!c0 v) = false) =
                (Finset.univ.filter fun v => c0 v = true) := by ext v; cases c0 v <;> simp
      have ht : (Finset.univ.filter fun v => (!c0 v) = true) =
                (Finset.univ.filter fun v => c0 v = false) := by ext v; cases c0 v <;> simp
      rw [hf, ht]
      omega
  -- Compute b G = |A| + |B| and maxDistEven = |A|.
  have hb_eq : b G = (A.card + B.card : ℕ) := by
    rw [b_eq_card_of_isBipartite G ⟨col0⟩, hAB_sum]
  have hmde_eq : maxDistEven = A.card := by
    dsimp only [maxDistEven]
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨v, _, rfl⟩ := hy
      rw [distEven_eq_part_card G hconn c hc v]
      cases hv : c v
      · exact le_rfl
      · exact hB_le_A
    · have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v0, hv0⟩ := hA_ne
      have hv0c : c v0 = false := (Finset.mem_filter.mp hv0).2
      have hval : distEven G v0 = A.card := by
        rw [distEven_eq_part_card G hconn c hc v0, hv0c]
      rw [← hval]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v0))
  -- Lower bound Ls G by the number of leaves of the spanning tree T.
  let L : Finset α := Finset.univ.filter fun v => T.degree v = 1
  have hLs_ge : (L.card : ℝ) ≤ Ls G := by
    let Tsub : G.Subgraph :=
      { verts := Set.univ
        Adj := T.Adj
        adj_sub := fun h => hT_span h
        edge_vert := fun _ => trivial
        symm := T.symm }
    apply le_csSup
    · refine ⟨(Fintype.card α : ℝ), ?_⟩
      rintro x ⟨S, _, rfl⟩
      have hle : (S.verts.toFinset.filter fun v => S.degree v = 1).card ≤ Fintype.card α := by
        calc (S.verts.toFinset.filter fun v => S.degree v = 1).card
            ≤ S.verts.toFinset.card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card α := Finset.card_univ
      dsimp only
      exact_mod_cast hle
    · refine ⟨Tsub, ⟨?_, ?_⟩, ?_⟩
      · exact fun _ => trivial
      · have hiso : Tsub.coe ≃g T :=
          { toFun := Subtype.val
            invFun := fun v => ⟨v, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by intro _ _; rfl }
        exact hiso.symm.isTree_iff.mp hT_tree
      · have hdeg : ∀ (v : α) (inst : Fintype (Tsub.neighborSet v)),
            @Subgraph.degree α G Tsub v inst = T.degree v := by
          intro v inst
          rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree]
          exact Fintype.card_congr
            { toFun := fun w => ⟨w.1, w.2⟩
              invFun := fun w => ⟨w.1, w.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        dsimp only
        refine congrArg (fun s : Finset α => (s.card : ℝ)) ?_
        ext v
        simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_univ, true_and, L]
        exact ⟨fun h => (hdeg v _) ▸ h.2, fun h => ⟨trivial, (hdeg v _).symm ▸ h⟩⟩
  -- Core natural-number inequality: 1 + G.indepNum ≤ L.card + B.card.
  have h_core : 1 + G.indepNum ≤ L.card + B.card := by
    by_cases h2 : Fintype.card α = 2
    · -- Special case n = 2 (K₂): |A| = 1, |B| = 1, |L| = 2, G.indepNum ≤ 1.
      have hB1 : B.card = 1 := by
        have hBpos : 1 ≤ B.card := by
          obtain ⟨u, hu⟩ := exists_leaf_of_isTree T hT_tree hcard_ge2
          have hnu : (T.neighborFinset u).Nonempty :=
            Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, hu]; omega)
          obtain ⟨w, hw⟩ := hnu
          have hne := hc (hT_span ((T.mem_neighborFinset u w).mp hw))
          cases hcu : c u <;> cases hcw : c w
          · exact absurd (by rw [hcu, hcw]) hne
          · exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hcw⟩⟩
          · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩⟩
          · exact absurd (by rw [hcu, hcw]) hne
        omega
      have hL2 : L.card = 2 := by
        have hsum := T.sum_degrees_eq_twice_card_edges
        have hedg : T.edgeFinset.card + 1 = Fintype.card α := hT_tree.card_edgeFinset
        have hpos : ∀ v : α, 1 ≤ T.degree v := fun v => by
          obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card Fintype.one_lt_card v
          obtain ⟨p⟩ := hT_tree.connected v w
          cases p with
          | nil => exact absurd rfl hw
          | @cons _ x _ hvx _ =>
            rw [← T.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨x, (T.mem_neighborFinset v x).mpr hvx⟩
        have hall1 : ∀ v : α, T.degree v = 1 := fun v => by
          by_contra hne
          have hge2 : 2 ≤ T.degree v := by have := hpos v; omega
          have hsum_ge : ∑ x : α, T.degree x ≥ 3 := by
            have h1 := Finset.add_sum_erase Finset.univ (fun x => T.degree x) (Finset.mem_univ v)
            have h2s : ∑ x ∈ Finset.univ.erase v, 1 ≤ ∑ x ∈ Finset.univ.erase v, T.degree x :=
              Finset.sum_le_sum fun x _ => hpos x
            have hcard_er : (Finset.univ.erase v).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h2]
            simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_er] at h2s
            omega
          omega
        simp [L, hall1, h2]
      have halpha : G.indepNum ≤ 1 := by
        obtain ⟨I0, hI0⟩ := G.exists_isNIndepSet_indepNum
        have hle : I0.card ≤ 1 := by
          by_contra hgt
          have hIuniv : I0 = Finset.univ :=
            Finset.eq_univ_of_card I0 (le_antisymm I0.card_le_univ (by omega))
          obtain ⟨u, hu⟩ := exists_leaf_of_isTree T hT_tree hcard_ge2
          have hnu : (T.neighborFinset u).Nonempty :=
            Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, hu]; omega)
          obtain ⟨v, hv⟩ := hnu
          have huv : G.Adj u v := hT_span ((T.mem_neighborFinset u v).mp hv)
          exact hI0.isIndepSet (by simp [hIuniv]) (by simp [hIuniv]) huv.ne huv
        simpa [hI0.card_eq] using hle
      omega
    · -- General case n ≥ 3: apply leaf-absorbing swap lemma + forest neighborhood bound.
      have hcard3 : 3 ≤ Fintype.card α := by omega
      obtain ⟨I0, hI0⟩ := G.exists_isNIndepSet_indepNum
      have hI0_T : T.IsIndepSet (I0 : Set α) := fun u hu v hv hne hadj =>
        hI0.isIndepSet hu hv hne (hT_span hadj)
      obtain ⟨I, hI_indep, hL_sub_I, hI0_le_I⟩ :=
        exists_leaf_absorbing_indep T hT_tree hcard3 I0 hI0_T
      have hα_le : G.indepNum ≤ I.card := by
        rw [← hI0.card_eq]; exact hI0_le_I
      let SA : Finset α := (I \ L) ∩ A
      let SB : Finset α := (I \ L) ∩ B
      have h_split : SA.card + SB.card = (I \ L).card := by
        have hd : Disjoint SA SB := by
          rw [Finset.disjoint_left]; intro v h1 h2
          have hA := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          have hB := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
          rw [hA] at hB; cases hB
        have hu : SA ∪ SB = I \ L := by
          ext v; simp only [SA, SB, A, B, Finset.mem_union, Finset.mem_inter,
            Finset.mem_filter, Finset.mem_univ, true_and]
          cases c v <;> simp
        rw [← Finset.card_union_of_disjoint hd, hu]
      have h_key : (I \ L).card + 1 ≤ B.card := by
        by_cases hSAne : SA.Nonempty
        · -- Case 1: S_A ≠ ∅. Forest edge bound gives |S_A| + 1 ≤ |N_T(S_A)|.
          have hSA_indep : ∀ u ∈ SA, ∀ v ∈ SA, ¬ T.Adj u v := fun u hu v hv hadj =>
            hI_indep (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).1
                     (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1 hadj.ne hadj
          have hSA_deg : ∀ u ∈ SA, 2 ≤ T.degree u := fun u hu => by
            have hnL : u ∉ L := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).2
            have hne1 : T.degree u ≠ 1 :=
              fun h1 => hnL (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩)
            have hpos : 1 ≤ T.degree u := by
              obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card Fintype.one_lt_card u
              obtain ⟨p⟩ := hT_tree.connected u w
              cases p with
              | nil => exact absurd rfl hw
              | @cons _ x _ hux _ =>
                rw [← T.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨x, (T.mem_neighborFinset u x).mpr hux⟩
            omega
          let N := SA.biUnion fun u => T.neighborFinset u
          have hnb : SA.card + 1 ≤ N.card :=
            forest_neighbor_card_ge T hT_tree SA hSAne hSA_indep hSA_deg
          have hN_sub_B : N ⊆ B := by
            intro v hv
            rw [Finset.mem_biUnion] at hv
            obtain ⟨u, hu, huv⟩ := hv
            have hcu : c u = false := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
            have hne := hc (hT_span ((T.mem_neighborFinset u v).mp huv))
            rw [hcu] at hne
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
            cases hcv : c v
            · exact absurd hcv hne.symm
            · rfl
          have hdisj_NB_SB : Disjoint N SB := by
            rw [Finset.disjoint_left]; intro v hvN hvSB
            rw [Finset.mem_biUnion] at hvN
            obtain ⟨u, hu, huv⟩ := hvN
            have huI : u ∈ I := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).1
            have hvI : v ∈ I := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvSB).1).1
            have hadj := (T.mem_neighborFinset u v).mp huv
            exact hI_indep huI hvI hadj.ne hadj
          have hNB_SB_le_B : N.card + SB.card ≤ B.card := by
            rw [← Finset.card_union_of_disjoint hdisj_NB_SB]
            exact Finset.card_le_card (Finset.union_subset hN_sub_B Finset.inter_subset_right)
          omega
        · -- Case 2: S_A = ∅. Exhibit a vertex of B outside S_B via any leaf u ∈ L.
          have hSA_empty : SA = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSAne
          have h_eq : (I \ L).card = SB.card := by
            have : SA.card = 0 := by simp [hSA_empty]
            omega
          rw [h_eq]
          obtain ⟨u, huL⟩ := exists_leaf_of_isTree T hT_tree hcard_ge2
          have huI : u ∈ I := hL_sub_I (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huL⟩)
          have hSB_sub : SB ⊆ B := Finset.inter_subset_right
          have hne_univ : ∃ x ∈ B, x ∉ SB := by
            by_cases huB : c u = true
            · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huB⟩, ?_⟩
              intro huSB
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp huSB).1).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huL⟩)
            · have hcu : c u = false := by cases h : c u <;> simp_all
              have hnu_pos : (T.neighborFinset u).Nonempty :=
                Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, huL]; omega)
              obtain ⟨x, hx⟩ := hnu_pos
              have hux : T.Adj u x := (T.mem_neighborFinset u x).mp hx
              have hcx : c x = true := by
                have hne := hc (hT_span hux); rw [hcu] at hne
                cases h : c x <;> simp_all
              refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩, ?_⟩
              intro hxSB
              have hxI : x ∈ I := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxSB).1).1
              exact hI_indep huI hxI hux.ne hux
          obtain ⟨x, hxB, hxSB⟩ := hne_univ
          have hlt : SB.card < B.card := Finset.card_lt_card
            (Finset.ssubset_iff_of_subset hSB_sub |>.mpr ⟨x, hxB, hxSB⟩)
          omega
      have hI_split : L.card + (I \ L).card = I.card := by
        have h1 : (I \ L).card + L.card = I.card :=
          Finset.card_sdiff_add_card_eq_card hL_sub_I
        omega
      omega
  have h_core_real : (1 : ℝ) + (G.indepNum : ℝ) + (A.card : ℝ) ≤
      (L.card : ℝ) + ((A.card : ℝ) + (B.card : ℝ)) := by
    have : 1 + G.indepNum + A.card ≤ L.card + (A.card + B.card) := by omega
    exact_mod_cast this
  rw [hmde_eq, hb_eq]
  push_cast at h_core_real ⊢
  linarith

/-- **WOWII Conjecture 180 holds unconditionally for every finite tree on at least two vertices.** -/
theorem conjecture180.variants.isTree
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.IsTree) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G :=
  conjecture180.variants.isBipartite G h.connected h.isBipartite

end MainTheorems

end WrittenOnTheWallII.GraphConjecture180
