import Target

private theorem mdDegree_mono_vertices {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    {s t : Finset (Fin n)} (hst : s ⊆ t) :
    mdDegreeIn G s v ≤ mdDegreeIn G t v := by
  classical
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ hst

private theorem mdDegree_mono_graph {n : ℕ} {G H : SimpleGraph (Fin n)} (hGH : G ≤ H)
    (s : Finset (Fin n)) (v : Fin n) : mdDegreeIn G s v ≤ mdDegreeIn H s v := by
  classical
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hwS, hwAdj⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwS, hGH hwAdj⟩

private theorem mdDegenerate_anti {n d : ℕ} {G H : SimpleGraph (Fin n)}
    (hGH : G ≤ H) (hH : mdDegenerate H d) : mdDegenerate G d := by
  intro s hs
  obtain ⟨v, hv, hvDeg⟩ := hH s hs
  exact ⟨v, hv, (mdDegree_mono_graph hGH s v).trans hvDeg⟩

private theorem mdDegree_le_card {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v : Fin n) : mdDegreeIn G s v ≤ s.card := by
  classical
  apply Finset.card_le_card
  exact Finset.filter_subset _ _

private theorem mdDegree_erase_self {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v : Fin n) :
    mdDegreeIn G (s.erase v) v = mdDegreeIn G s v := by
  classical
  unfold mdDegreeIn
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => G.irrefl (he ▸ h.2), h.1⟩, h.2⟩⟩

private theorem mdDegree_succ_le_card {n : ℕ} (G : SimpleGraph (Fin n))
    {s : Finset (Fin n)} {v : Fin n} (hv : v ∈ s) : mdDegreeIn G s v + 1 ≤ s.card := by
  classical
  have hm := mdDegree_le_card G (s.erase v) v
  rw [mdDegree_erase_self, Finset.card_erase_of_mem hv] at hm
  have := Finset.card_pos.mpr ⟨v,hv⟩
  omega

private def mdOrderValid {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    List (Fin n) → Prop
  | [] => True
  | v :: rest => mdDegreeIn G rest.toFinset v ≤ d ∧ mdOrderValid G d rest

private theorem mdOrder_exists {n d : ℕ} {G : SimpleGraph (Fin n)} (hG : mdDegenerate G d)
    (s : Finset (Fin n)) :
    ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = s ∧ mdOrderValid G d l := by
  classical
  induction hCard : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v,hv,hdeg⟩ := hG s hs
      have hSmall : (s.erase v).card < m := by
        rw [← hCard, Finset.card_erase_of_mem hv]
        have := Finset.card_pos.mpr hs
        omega
      obtain ⟨l, hNodup, hSet, hValid⟩ := ih _ hSmall (s.erase v) rfl
      have hNot : v ∉ l := by
        rw [← List.mem_toFinset, hSet]
        exact Finset.notMem_erase _ _
      refine ⟨v :: l, List.nodup_cons.mpr ⟨hNot,hNodup⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, hSet, Finset.insert_erase hv]
      · change mdDegreeIn G l.toFinset v ≤ d ∧ mdOrderValid G d l
        rw [hSet, mdDegree_erase_self]
        exact ⟨hdeg,hValid⟩
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      exact ⟨[], by simp, by simp [he], trivial⟩

private theorem mdOrder_valid_subset {n d : ℕ} {G : SimpleGraph (Fin n)}
    {l : List (Fin n)} (hl : mdOrderValid G d l)
    (s : Finset (Fin n)) (hs : s.Nonempty) (hsub : s ⊆ l.toFinset) :
    ∃ v ∈ s, mdDegreeIn G s v ≤ d := by
  classical
  induction l with
  | nil =>
    obtain ⟨v, hv⟩ := hs
    simpa using hsub hv
  | cons v rest ih =>
    change mdDegreeIn G rest.toFinset v ≤ d ∧ mdOrderValid G d rest at hl
    have herase : s.erase v ⊆ rest.toFinset := by
      intro w hw
      obtain ⟨hne, hws⟩ := Finset.mem_erase.mp hw
      have h := hsub hws
      rw [List.toFinset_cons, Finset.mem_insert] at h
      exact h.resolve_left hne
    by_cases hv : v ∈ s
    · refine ⟨v, hv, ?_⟩
      rw [← mdDegree_erase_self]
      exact (mdDegree_mono_vertices G v herase).trans hl.1
    · exact ih hl.2 (by simpa [Finset.erase_eq_of_notMem hv] using herase)

private theorem mdOrder_degenerate {n d : ℕ} {G : SimpleGraph (Fin n)}
    {l : List (Fin n)} (hSet : l.toFinset = Finset.univ) (hValid : mdOrderValid G d l) :
    mdDegenerate G d := by
  intro vertices hv
  apply mdOrder_valid_subset hValid vertices hv
  rw [hSet]
  exact Finset.subset_univ _

private noncomputable def mdAdjIndicator {n : ℕ} (G : SimpleGraph (Fin n))
    (v w : Fin n) : ℕ := by
  classical
  exact if G.Adj v w then 1 else 0

private theorem mdDegreeIn_insert {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v w : Fin n) (hw : w ∉ s) :
    mdDegreeIn G (insert w s) v =
      mdDegreeIn G s v + mdAdjIndicator G v w := by
  classical
  unfold mdDegreeIn mdAdjIndicator
  by_cases ha : G.Adj v w
  · have hwn : w ∉ s.filter (fun x => G.Adj v x) := fun ht => hw (Finset.mem_filter.mp ht).1
    simp [Finset.filter_insert, ha, Finset.card_insert_of_notMem hwn]
  · simp [Finset.filter_insert, ha]

private noncomputable def mdLaterSum {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (Fin n) → ℕ
  | [] => 0
  | v :: rest => mdDegreeIn G rest.toFinset v + mdLaterSum G rest

private theorem mdDegreeSum_eq_twice_later {n : ℕ} (G : SimpleGraph (Fin n))
    (l : List (Fin n)) (hNodup : l.Nodup) :
    (∑ v ∈ l.toFinset, mdDegreeIn G l.toFinset v) = 2 * mdLaterSum G l := by
  classical
  induction l with
  | nil => simp [mdLaterSum]
  | cons v l ih =>
    obtain ⟨hv, hNodup⟩ := List.nodup_cons.mp hNodup
    have hv' : v ∉ l.toFinset := by simpa using hv
    rw [List.toFinset_cons, Finset.sum_insert hv', mdLaterSum]
    rw [mdDegreeIn_insert G _ v v hv']
    simp only [mdAdjIndicator, SimpleGraph.irrefl, ite_false, add_zero]
    simp_rw [mdDegreeIn_insert G l.toFinset _ v hv']
    rw [Finset.sum_add_distrib, ih hNodup]
    have hSymm : (∑ x ∈ l.toFinset, mdAdjIndicator G x v) =
        mdDegreeIn G l.toFinset v := by
      unfold mdDegreeIn mdAdjIndicator
      simp_rw [show ∀ x, G.Adj x v ↔ G.Adj v x from fun x => G.adj_comm x v]
      simp [Finset.sum_filter]
    rw [hSymm]
    omega

private theorem mdLaterSum_le {n d : ℕ} {G : SimpleGraph (Fin n)}
    (l : List (Fin n)) (hvalid : mdOrderValid G d l) :
    mdLaterSum G l ≤ ∑ j ∈ Finset.range l.length, min d j := by
  induction l with
  | nil => simp [mdLaterSum]
  | cons v l ih =>
    change mdDegreeIn G l.toFinset v ≤ d ∧ mdOrderValid G d l at hvalid
    have hlen : mdDegreeIn G l.toFinset v ≤ l.length :=
      (mdDegree_le_card G _ _).trans (List.toFinset_card_le l)
    rw [List.length_cons, Finset.sum_range_succ, mdLaterSum, add_comm]
    exact Nat.add_le_add (ih hvalid.2) (le_min hvalid.1 hlen)

private theorem mdDegreeSum_le {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : mdDegenerate G d) :
    (∑ v, mdDegreeIn G Finset.univ v) ≤ 2 * ∑ j ∈ Finset.range n, min d j := by
  classical
  obtain ⟨l, hlnd, hlset, hlval⟩ := mdOrder_exists hG Finset.univ
  have hlen : l.length = n := by
    rw [← List.toFinset_card_of_nodup hlnd, hlset, Finset.card_univ, Fintype.card_fin]
  have he := mdDegreeSum_eq_twice_later G l hlnd
  rw [hlset] at he
  rw [he]
  have hle := mdLaterSum_le l hlval
  rw [hlen] at hle
  exact Nat.mul_le_mul_left _ hle

private theorem mdDegree_sup_edge_other {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) {u v w : Fin n} (hu : w ≠ u) (hv : w ≠ v) :
    mdDegreeIn (G ⊔ SimpleGraph.edge u v) s w = mdDegreeIn G s w := by
  classical
  unfold mdDegreeIn
  congr 1
  ext x
  simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hu, hv]

private theorem mdDegree_sup_edge_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) {u v : Fin n} (hv : v ∉ s) (hu : u ≠ v) :
    mdDegreeIn (G ⊔ SimpleGraph.edge u v) s u = mdDegreeIn G s u := by
  classical
  unfold mdDegreeIn
  congr 1
  ext x
  simp only [Finset.mem_filter, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro ⟨hs, ha | ⟨he, _⟩⟩
    · exact ⟨hs, ha⟩
    · rcases he with ⟨_, rfl⟩ | ⟨he, _⟩
      · exact (hv hs).elim
      · exact (hu he).elim
  · intro h
    exact ⟨h.1, Or.inl h.2⟩

private theorem mdDegree_sup_edge_at {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) {u v : Fin n} (hv : v ∈ s) (huv : u ≠ v)
    (ha : ¬ G.Adj u v) :
    mdDegreeIn (G ⊔ SimpleGraph.edge u v) s u = mdDegreeIn G s u + 1 := by
  classical
  have hi : (G ⊔ SimpleGraph.edge u v).Adj u v :=
    Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl,rfl⟩,huv⟩)
  nth_rw 1 [← Finset.insert_erase hv]
  rw [mdDegreeIn_insert _ _ _ _ (Finset.notMem_erase _ _),
      mdDegree_sup_edge_missing G _ (Finset.notMem_erase _ _) huv]
  nth_rw 2 [← Finset.insert_erase hv]
  rw [mdDegreeIn_insert _ _ _ _ (Finset.notMem_erase _ _)]
  simp [mdAdjIndicator, hi, ha]

private theorem mdDegree_eq_of_adj {n : ℕ} {G H : SimpleGraph (Fin n)}
    (s : Finset (Fin n)) (v : Fin n) (h : ∀ w ∈ s, G.Adj v w ↔ H.Adj v w) :
    mdDegreeIn G s v = mdDegreeIn H s v := by
  classical
  unfold mdDegreeIn
  congr 1
  ext w
  simp only [Finset.mem_filter]
  exact ⟨fun hw => ⟨hw.1,(h w hw.1).mp hw.2⟩, fun hw => ⟨hw.1,(h w hw.1).mpr hw.2⟩⟩

private theorem mdOrder_transfer {n d : ℕ} {G H : SimpleGraph (Fin n)}
    (l : List (Fin n)) (h : ∀ v ∈ l, ∀ w ∈ l, G.Adj v w ↔ H.Adj v w) :
    mdOrderValid G d l ↔ mdOrderValid H d l := by
  classical
  induction l with
  | nil => rfl
  | cons v l ih =>
    change (mdDegreeIn G l.toFinset v ≤ d ∧ mdOrderValid G d l) ↔
      (mdDegreeIn H l.toFinset v ≤ d ∧ mdOrderValid H d l)
    have hDeg : mdDegreeIn G l.toFinset v = mdDegreeIn H l.toFinset v :=
      mdDegree_eq_of_adj _ _ (fun w hw => h _ List.mem_cons_self _
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hw)))
    rw [hDeg, ih]
    exact fun v hv w hw => h v (List.mem_cons_of_mem _ hv) w (List.mem_cons_of_mem _ hw)

private theorem mdEdge_spare {n d : ℕ} {G : SimpleGraph (Fin n)}
    (l : List (Fin n)) (hn : l.Nodup) (hV : mdOrderValid G d l)
    (hSpare : mdLaterSum G l < ∑ j ∈ Finset.range l.length, min d j) :
    ∃ (u v : Fin n), u ∈ l ∧ v ∈ l ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      mdOrderValid (G ⊔ SimpleGraph.edge u v) d l := by
  classical
  induction l with
  | nil => simp [mdLaterSum] at hSpare
  | cons w l ih =>
    obtain ⟨hwn, hNodup⟩ := List.nodup_cons.mp hn
    change mdDegreeIn G l.toFinset w ≤ d ∧ mdOrderValid G d l at hV
    by_cases hFirst : mdDegreeIn G l.toFinset w < min d l.length
    · have hMiss : ∃ v ∈ l, ¬ G.Adj w v := by
        by_contra! h
        have hAll : l.toFinset.filter (G.Adj w) = l.toFinset := by
          apply Finset.filter_true_of_mem
          intro v hv
          exact h v (List.mem_toFinset.mp hv)
        have hEq : mdDegreeIn G l.toFinset w = l.length := by
          unfold mdDegreeIn
          rw [hAll, List.toFinset_card_of_nodup hNodup]
        omega
      obtain ⟨v,hv,hAdj⟩ := hMiss
      have hNe : w ≠ v := fun he => hwn (he.symm ▸ hv)
      refine ⟨w,v,List.mem_cons_self,List.mem_cons_of_mem _ hv,hNe,hAdj,?_⟩
      change mdDegreeIn (G ⊔ SimpleGraph.edge w v) l.toFinset w ≤ d ∧
        mdOrderValid (G ⊔ SimpleGraph.edge w v) d l
      constructor
      · rw [mdDegree_sup_edge_at G _ (List.mem_toFinset.mpr hv) hNe hAdj]
        exact hFirst.trans_le (min_le_left _ _)
      · apply (mdOrder_transfer l ?_).mp hV.2
        intro a ha b hb
        have ha' : a ≠ w := fun he => hwn (he ▸ ha)
        have hb' : b ≠ w := fun he => hwn (he ▸ hb)
        simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, ha', hb']
    · have hSm : mdLaterSum G l < ∑ j ∈ Finset.range l.length, min d j := by
        rw [mdLaterSum, List.length_cons, Finset.sum_range_succ] at hSpare
        omega
      obtain ⟨u,v,hu,hv,hne,ha,hvalid⟩ := ih hNodup hV.2 hSm
      refine ⟨u,v,List.mem_cons_of_mem _ hu,List.mem_cons_of_mem _ hv,hne,ha,?_⟩
      change mdDegreeIn (G ⊔ SimpleGraph.edge u v) l.toFinset w ≤ d ∧
        mdOrderValid (G ⊔ SimpleGraph.edge u v) d l
      have hwu : w ≠ u := fun he => hwn (he.symm ▸ hu)
      have hwv : w ≠ v := fun he => hwn (he.symm ▸ hv)
      rw [mdDegree_sup_edge_other G _ hwu hwv]
      exact ⟨hV.1,hvalid⟩

private theorem mdMax_degreeSum {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : mdMaximalDegenerate G d) :
    (∑ v, mdDegreeIn G Finset.univ v) = 2 * ∑ j ∈ Finset.range n, min d j := by
  classical
  obtain ⟨l, hn, hs, hv⟩ := mdOrder_exists hG.1 Finset.univ
  have hLen : l.length = n := by
    rw [← List.toFinset_card_of_nodup hn, hs, Finset.card_univ, Fintype.card_fin]
  have hExact : mdLaterSum G l = ∑ j ∈ Finset.range l.length, min d j := by
    apply le_antisymm (mdLaterSum_le l hv)
    apply le_of_not_gt
    intro hSpare
    obtain ⟨u,v,_,_,hne,hNot,hValid⟩ := mdEdge_spare l hn hv hSpare
    let H := G ⊔ SimpleGraph.edge u v
    have he : H = G := hG.2 H le_sup_left (mdOrder_degenerate hs hValid)
    have hEdge : H.Adj u v := by
      apply Or.inr
      exact (SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩
    exact hNot (he ▸ hEdge)
  simpa only [hs, hExact, hLen] using mdDegreeSum_eq_twice_later G l hn

private theorem mdMax_minDegree {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hn : d < n) (hG : mdMaximalDegenerate G d) (v : Fin n) :
    d ≤ mdDegreeIn G Finset.univ v := by
  classical
  by_contra! hv
  have hNon : ∃ w : Fin n, w ≠ v ∧ ¬ G.Adj v w := by
    by_contra! h
    have he : mdDegreeIn G Finset.univ v = n - 1 := by
      rw [← mdDegree_erase_self]
      unfold mdDegreeIn
      rw [Finset.filter_true_of_mem]
      · simp [Finset.card_erase_of_mem]
      · intro w hw
        exact h w (Finset.mem_erase.mp hw).1
    omega
  obtain ⟨w, hne, hw⟩ := hNon
  let H := G ⊔ SimpleGraph.edge v w
  have hHD : mdDegenerate H d := by
    intro s hs
    by_cases hvs : v ∈ s
    · refine ⟨v, hvs, ?_⟩
      apply le_trans (mdDegree_mono_vertices H v (Finset.subset_univ _))
      change mdDegreeIn (G ⊔ SimpleGraph.edge v w) Finset.univ v ≤ d
      rw [mdDegree_sup_edge_at G _ (Finset.mem_univ _) hne.symm hw]
      exact hv
    · obtain ⟨x,hxs,hx⟩ := hG.1 s hs
      refine ⟨x,hxs,?_⟩
      have hxv : x ≠ v := fun he => hvs (he ▸ hxs)
      have he : mdDegreeIn H s x = mdDegreeIn G s x := by
        apply mdDegree_eq_of_adj
        intro y hy
        have hyv : y ≠ v := fun he => hvs (he ▸ hy)
        change (G.Adj x y ∨ (SimpleGraph.edge v w).Adj x y) ↔ G.Adj x y
        simp [SimpleGraph.edge_adj, hxv, hyv]
      rwa [he]
  have he := hG.2 H le_sup_left hHD
  have hAdj : H.Adj v w := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne.symm⟩)
  exact hw (he ▸ hAdj)

private noncomputable def mdBelow {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => mdDegreeIn G Finset.univ v < a)

private theorem mdBelow_card_le {n d k : ℕ} (G : SimpleGraph (Fin n))
    (hMin : ∀ v, d ≤ mdDegreeIn G Finset.univ v) (i : ℕ) :
    (mdBelow G (d+i*(k+1))).card ≤ i * mdSpread G k := by
  classical
  induction i with
  | zero =>
    simp only [Nat.zero_mul, add_zero, Nat.le_zero]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (not_lt_of_ge (hMin v)) (Finset.mem_filter.mp hv).2
  | succ i ih =>
    let a := d+i*(k+1)
    let layer := Finset.univ.filter (fun v : Fin n =>
      a ≤ mdDegreeIn G Finset.univ v ∧ mdDegreeIn G Finset.univ v ≤ a+k)
    have he : mdBelow G (d+(i+1)*(k+1)) = mdBelow G a ∪ layer := by
      ext v
      simp only [mdBelow, layer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [a]
      rw [Nat.add_mul]
      simp only [one_mul]
      omega
    have hl : layer.card ≤ mdSpread G k := by
      by_cases ha : a < n
      · unfold mdSpread
        exact Finset.le_sup (f := fun j =>
          (Finset.univ.filter (fun v : Fin n => j ≤ mdDegreeIn G Finset.univ v ∧
            mdDegreeIn G Finset.univ v ≤ j+k)).card) (Finset.mem_range.mpr ha)
      · have hempty : layer = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro v hv
          have h1 := (Finset.mem_filter.mp hv).2.1
          have h2 := mdDegree_succ_le_card G (Finset.mem_univ v)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          omega
        simp [hempty]
    rw [he, Nat.succ_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih hl)

private theorem mdLayer_lower {n d k : ℕ} (G : SimpleGraph (Fin n))
    (hMin : ∀ v, d ≤ mdDegreeIn G Finset.univ v) (t : ℕ) :
    (t+1)*n ≤
      (∑ i ∈ Finset.range (t+1),
        (Finset.univ.filter (fun v : Fin n => d+i*(k+1) ≤ mdDegreeIn G Finset.univ v)).card) +
        (∑ i ∈ Finset.range (t+1), i)*mdSpread G k := by
  classical
  have hOne (i : ℕ) : n ≤
      (Finset.univ.filter (fun v : Fin n => d+i*(k+1) ≤ mdDegreeIn G Finset.univ v)).card +
        i*mdSpread G k := by
    have hLe := mdBelow_card_le (k := k) G hMin i
    have he : (mdBelow G (d+i*(k+1))).card +
        (Finset.univ.filter (fun v : Fin n => d+i*(k+1) ≤ mdDegreeIn G Finset.univ v)).card = n := by
      unfold mdBelow
      simpa only [not_lt, Finset.card_univ,Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun v => mdDegreeIn G Finset.univ v < d+i*(k+1)))
    omega
  calc
    (t+1)*n = ∑ _i ∈ Finset.range (t+1), n := by simp
    _ ≤ ∑ i ∈ Finset.range (t+1),
        ((Finset.univ.filter (fun v : Fin n => d+i*(k+1) ≤ mdDegreeIn G Finset.univ v)).card +
        i*mdSpread G k) :=
      Finset.sum_le_sum fun i _ => hOne i
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

private theorem mdLayer_sum_bound {n d k : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    (k+1)*(∑ i ∈ Finset.range t,
      (Finset.univ.filter (fun v : Fin n => d+(i+1)*(k+1) ≤ mdDegreeIn G Finset.univ v)).card) ≤
        ∑ v, (mdDegreeIn G Finset.univ v - d) := by
  classical
  have hSwitch : (∑ i ∈ Finset.range t,
      (Finset.univ.filter (fun v : Fin n => d+(i+1)*(k+1) ≤ mdDegreeIn G Finset.univ v)).card) =
      ∑ v : Fin n, ((Finset.range t).filter (fun i =>
        d+(i+1)*(k+1) ≤ mdDegreeIn G Finset.univ v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hSwitch, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  let D := mdDegreeIn G Finset.univ v - d
  have hcard : ((Finset.range t).filter (fun i =>
      d+(i+1)*(k+1) ≤ mdDegreeIn G Finset.univ v)).card ≤ D/(k+1) := by
    rw [← Finset.card_range (D/(k+1))]
    apply Finset.card_le_card
    intro i hi
    apply Finset.mem_range.mpr
    have him := (Finset.mem_filter.mp hi).2
    have hs : (i+1)*(k+1) ≤ D := by dsimp [D]; omega
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr hs)
  calc
    _ ≤ (k+1)*(D/(k+1)) := Nat.mul_le_mul_left _ hcard
    _ ≤ D := Nat.mul_div_le D (k+1)

private theorem mdSpread_double_lower {n d k : ℕ} {G : SimpleGraph (Fin n)}
    (hn : d < n) (hG : mdMaximalDegenerate G d) (t : ℕ) :
    2 * ((t : ℝ) * (k+1) - d) * n ≤
      (k+1 : ℝ) * t * (t+1) * (mdSpread G k : ℝ) := by
  classical
  let count (i : ℕ) := (Finset.univ.filter
    (fun v : Fin n => d+i*(k+1) ≤ mdDegreeIn G Finset.univ v)).card
  let L := ∑ i ∈ Finset.range t, count (i+1)
  let S := ∑ i ∈ Finset.range (t+1), i
  have hMin := mdMax_minDegree hn hG
  have hZero : count 0 = n := by
    simp [count, hMin]
  have hA := mdLayer_lower (k := k) G hMin t
  change (t+1)*n ≤ (∑ i ∈ Finset.range (t+1), count i)+S*mdSpread G k at hA
  rw [Finset.sum_range_succ' count t, hZero] at hA
  have hB : (k+1)*L ≤ d*n := by
    have hBound := mdLayer_sum_bound (d := d) (k := k) G t
    change (k+1)*L ≤ ∑ v, (mdDegreeIn G Finset.univ v - d) at hBound
    rw [Finset.sum_tsub_distrib _ (fun v _ => hMin v)] at hBound
    have hs : (∑ v : Fin n, d) = n*d := by simp
    rw [hs] at hBound
    have hdeg := mdDegreeSum_le hG.1
    have hone : (∑ j ∈ Finset.range n, min d j) ≤ n*d := calc
      _ ≤ ∑ _j ∈ Finset.range n, d := Finset.sum_le_sum fun j _ => min_le_left _ _
      _ = n*d := by simp
    have htwo := Nat.mul_le_mul_left 2 hone
    have := hdeg.trans htwo
    have hdn : d*n = n*d := Nat.mul_comm _ _
    rw [hdn]
    omega
  have hTri : S*2 = (t+1)*t := by
    dsimp [S]
    simpa using Finset.sum_range_id_mul_two (t+1)
  have hAR : ((t:ℝ)+1)*n ≤ (L:ℝ)+n+(S:ℝ)*mdSpread G k := by
    exact_mod_cast hA
  have hBR : ((k:ℝ)+1)*L ≤ (d:ℝ)*n := by exact_mod_cast hB
  have hTR : (S:ℝ)*2 = ((t:ℝ)+1)*t := by exact_mod_cast hTri
  have hAR' := mul_le_mul_of_nonneg_left hAR (show 0 ≤ (k:ℝ)+1 by positivity)
  linarith only [hAR', hBR, congrArg (fun x : ℝ => x*((k:ℝ)+1)*mdSpread G k) hTR]

private theorem mdMax_of_degreeSum {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hD : mdDegenerate G d)
    (hSat : (∑ v, mdDegreeIn G Finset.univ v) = 2 * ∑ j ∈ Finset.range n, min d j) :
    mdMaximalDegenerate G d := by
  classical
  refine ⟨hD, ?_⟩
  intro H hGH hHD
  by_contra hne
  have hdiff : ∃ u v, H.Adj u v ∧ ¬ G.Adj u v := by
    by_contra! h
    exact hne (le_antisymm (fun u v he => h u v he) hGH)
  obtain ⟨u,v,hH,hG⟩ := hdiff
  have hstrict : mdDegreeIn G Finset.univ u < mdDegreeIn H Finset.univ u := by
    unfold mdDegreeIn
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hGH (Finset.mem_filter.mp hw).2⟩
    · intro he
      have hIn : v ∈ Finset.univ.filter (H.Adj u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hH⟩
      exact hG (Finset.mem_filter.mp (he.symm ▸ hIn)).2
  have hSum : (∑ w, mdDegreeIn G Finset.univ w) < ∑ w, mdDegreeIn H Finset.univ w :=
    Finset.sum_lt_sum (fun w _ => mdDegree_mono_graph hGH _ w) ⟨u, Finset.mem_univ _,hstrict⟩
  rw [hSat] at hSum
  exact (not_lt_of_ge (mdDegreeSum_le hHD)) hSum

private def mdPathPower (n d : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val < v.val ∧ v.val - u.val ≤ d) ∨
    (v.val < u.val ∧ u.val - v.val ≤ d)
  symm := ⟨by intro u v; exact or_comm.mp⟩
  loopless := ⟨by intro u; simp⟩

private theorem mdPathPower_degreeBefore {n d : ℕ} (v : Fin n) :
    mdDegreeIn (mdPathPower n d) (Finset.Iio v) v = min d v.val := by
  classical
  let a : Fin n := ⟨v.val-d, lt_of_le_of_lt (Nat.sub_le _ _) v.isLt⟩
  unfold mdDegreeIn
  have hSet : (Finset.Iio v).filter ((mdPathPower n d).Adj v) = Finset.Ico a v := by
    ext w
    rw [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Ico]
    change (w.val < v.val ∧ ((v.val < w.val ∧ w.val-v.val ≤ d) ∨
      (w.val < v.val ∧ v.val-w.val ≤ d))) ↔ (v.val-d ≤ w.val ∧ w.val < v.val)
    omega
  have hCard := congrArg Finset.card hSet
  rw [Fin.card_Ico] at hCard
  dsimp [a] at hCard
  exact hCard.trans (by omega)

private theorem mdPathPower_degenerate {n d : ℕ} : mdDegenerate (mdPathPower n d) d := by
  classical
  intro s hs
  let v := s.max' hs
  have hv : v ∈ s := Finset.max'_mem _ _
  refine ⟨v, hv, ?_⟩
  rw [← mdDegree_erase_self]
  have hsub : s.erase v ⊆ Finset.Iio v := by
    intro w hw
    obtain ⟨hne, hws⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.le_max' _ _ hws) hne)
  exact (mdDegree_mono_vertices _ _ hsub).trans
    (mdPathPower_degreeBefore (d := d) v ▸ min_le_left _ _)

private theorem mdSum_before {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ v, mdDegreeIn G Finset.univ v) =
      2 * ∑ v, mdDegreeIn G (Finset.Iio v) v := by
  classical
  have hSplit (v : Fin n) : mdDegreeIn G Finset.univ v =
      mdDegreeIn G (Finset.Iio v) v + mdDegreeIn G (Finset.Ioi v) v := by
    unfold mdDegreeIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      constructor
      · intro ha
        rcases lt_trichotomy w v with ht | he | ht
        · exact Or.inl ⟨ht,ha⟩
        · exact (G.irrefl (he ▸ ha)).elim
        · exact Or.inr ⟨ht,ha⟩
      · exact fun h => h.elim And.right And.right
    · apply Finset.disjoint_left.mpr
      intro w hw1 hw2
      have h1 := Finset.mem_Iio.mp (Finset.mem_filter.mp hw1).1
      have h2 := Finset.mem_Ioi.mp (Finset.mem_filter.mp hw2).1
      exact (not_lt_of_ge h1.le) h2
  have hFlip : (∑ v, mdDegreeIn G (Finset.Ioi v) v) =
      ∑ v, mdDegreeIn G (Finset.Iio v) v := by
    have hBefore (v : Fin n) :
        mdDegreeIn G (Finset.Iio v) v = ∑ w : Fin n, if w < v ∧ G.Adj v w then 1 else 0 := by
      unfold mdDegreeIn
      rw [← Finset.card_filter]
      apply congrArg Finset.card
      ext w
      simp [Finset.mem_filter, Finset.mem_Iio]
    have hAfter (v : Fin n) :
        mdDegreeIn G (Finset.Ioi v) v = ∑ w : Fin n, if v < w ∧ G.Adj v w then 1 else 0 := by
      unfold mdDegreeIn
      rw [← Finset.card_filter]
      apply congrArg Finset.card
      ext w
      simp [Finset.mem_filter, Finset.mem_Ioi]
    simp_rw [hAfter, hBefore]
    rw [Finset.sum_comm]
    simp_rw [show ∀ v w, G.Adj w v = G.Adj v w from fun v w => propext (G.adj_comm w v)]
  simp_rw [hSplit]
  rw [Finset.sum_add_distrib, hFlip, two_mul]

private theorem mdMax_of_orderedDegree {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ v : Fin n, mdDegreeIn G (Finset.Iio v) v = min d v.val) :
    mdMaximalDegenerate G d := by
  classical
  apply mdMax_of_degreeSum
  · intro s hs
    let v := s.max' hs
    have hv : v ∈ s := Finset.max'_mem _ _
    refine ⟨v,hv,?_⟩
    rw [← mdDegree_erase_self]
    have hsub : s.erase v ⊆ Finset.Iio v := by
      intro w hw
      obtain ⟨hne, hws⟩ := Finset.mem_erase.mp hw
      exact Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.le_max' _ _ hws) hne)
    exact (mdDegree_mono_vertices G _ hsub).trans (hG v ▸ min_le_left _ _)
  · rw [mdSum_before]
    simp_rw [hG]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => min d j)]

private theorem mdSpread_le_of_fibres {n k B : ℕ} (G : SimpleGraph (Fin n))
    (E : Finset (Fin n)) (label : Fin n → ℕ) (base : ℕ)
    (hDegree : ∀ v ∉ E, mdDegreeIn G Finset.univ v = base+label v*(k+1))
    (hFibre : ∀ j, (Finset.univ.filter (fun v => label v = j ∧ v ∉ E)).card ≤ B) :
    mdSpread G k ≤ B+E.card := by
  classical
  unfold mdSpread
  apply Finset.sup_le
  intro a _
  let band := Finset.univ.filter (fun v : Fin n =>
    a ≤ mdDegreeIn G Finset.univ v ∧ mdDegreeIn G Finset.univ v ≤ a+k)
  by_cases h : (band \ E).Nonempty
  · obtain ⟨v,hv⟩ := h
    have hV := Finset.mem_sdiff.mp hv
    have hSub : band ⊆ (Finset.univ.filter (fun w => label w = label v ∧ w ∉ E)) ∪ E := by
      intro w hw
      by_cases hE : w ∈ E
      · exact Finset.mem_union_right _ hE
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_, hE⟩
        have hvBand := (Finset.mem_filter.mp hV.1).2
        have hwBand := (Finset.mem_filter.mp hw).2
        rw [hDegree v hV.2] at hvBand
        rw [hDegree w hE] at hwBand
        rcases lt_trichotomy (label w) (label v) with hlt | he | hgt
        · have hMul := Nat.mul_le_mul_right (k+1) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at hMul
          omega
        · exact he
        · have hMul := Nat.mul_le_mul_right (k+1) (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_mul] at hMul
          omega
    exact (Finset.card_le_card hSub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (hFibre _) _))
  · have hSub : band ⊆ E := by
      intro v hv
      by_contra hn
      exact h ⟨v,Finset.mem_sdiff.mpr ⟨hv,hn⟩⟩
    exact (Finset.card_le_card hSub).trans (Nat.le_add_left _ _)

private def mdFromPredecessors {n : ℕ} (pred : Fin n → Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := (u < v ∧ u ∈ pred v) ∨ (v < u ∧ v ∈ pred u)
  symm := ⟨by intro u v; exact or_comm.mp⟩
  loopless := ⟨by intro u; simp⟩

private theorem mdPredecessor_degreeBefore {n : ℕ} (pred : Fin n → Finset (Fin n))
    (hPred : ∀ v, pred v ⊆ Finset.Iio v) (v : Fin n) :
    mdDegreeIn (mdFromPredecessors pred) (Finset.Iio v) v = (pred v).card := by
  classical
  unfold mdDegreeIn
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, Finset.mem_Iio]
  change (w < v ∧ ((v < w ∧ v ∈ pred w) ∨ (w < v ∧ w ∈ pred v))) ↔
    w ∈ pred v
  constructor
  · rintro ⟨hlt, ⟨hgt, _⟩ | ⟨_, hw⟩⟩
    · exact (lt_asymm hlt hgt).elim
    · exact hw
  · intro hw
    have hlt := Finset.mem_Iio.mp (hPred v hw)
    exact ⟨hlt,Or.inr ⟨hlt,hw⟩⟩

private theorem mdPredecessor_degree {n : ℕ} (pred : Fin n → Finset (Fin n))
    (hPred : ∀ v, pred v ⊆ Finset.Iio v) (v : Fin n) :
    mdDegreeIn (mdFromPredecessors pred) Finset.univ v =
      (pred v).card + (Finset.univ.filter (fun w => v ∈ pred w)).card := by
  classical
  unfold mdDegreeIn
  have hDisj : Disjoint (pred v) (Finset.univ.filter (fun w => v ∈ pred w)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hIncoming
    exact lt_asymm (Finset.mem_Iio.mp (hPred v hw))
      (Finset.mem_Iio.mp (hPred w (Finset.mem_filter.mp hIncoming).2))
  rw [← Finset.card_union_of_disjoint hDisj]
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  change ((v < w ∧ v ∈ pred w) ∨ (w < v ∧ w ∈ pred v)) ↔
    w ∈ pred v ∨ v ∈ pred w
  constructor
  · rintro (⟨_, hw⟩ | ⟨_, hw⟩)
    · exact Or.inr hw
    · exact Or.inl hw
  · rintro (hw | hw)
    · exact Or.inr ⟨Finset.mem_Iio.mp (hPred v hw), hw⟩
    · exact Or.inl ⟨Finset.mem_Iio.mp (hPred w hw), hw⟩

private def mdBipartiteSlots (a m i j : ℕ) : Prop :=
  ∃ slot < a, (i*a+slot)%m = j

private instance mdSlotsDecidable (a m i j : ℕ) : Decidable (mdBipartiteSlots a m i j) :=
  inferInstanceAs (Decidable (∃ slot < a, (i*a+slot)%m = j))

private theorem mdSlot_unique {a m i x y : ℕ} (ham : a ≤ m)
    (hx : x < a) (hy : y < a) (he : (i*a+x)%m = (i*a+y)%m) : x = y := by
  have hmod : x ≡ y [MOD m] := Nat.ModEq.add_left_cancel' (c := i*a) he
  change x % m = y % m at hmod
  rwa [Nat.mod_eq_of_lt (hx.trans_le ham), Nat.mod_eq_of_lt (hy.trans_le ham)] at hmod

private theorem mdSlots_row {a m i : ℕ} (hm : 0 < m) (ham : a ≤ m) :
    ((Finset.range m).filter (mdBipartiteSlots a m i)).card = a := by
  classical
  calc
    _ = (Finset.range a).card := ?_
    _ = a := Finset.card_range _
  symm
  apply Finset.card_nbij (fun r => (i*a+r)%m)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm),
      r, Finset.mem_range.mp hr, rfl⟩
  · intro x hx y hy he
    exact mdSlot_unique ham (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) he
  · intro j hj
    obtain ⟨r, hr, rfl⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨r, Finset.mem_range.mpr hr, rfl⟩

private theorem mdSlots_column {a m s b j : ℕ} (hm : 0 < m) (ham : a ≤ m)
    (hs : s*a = b*m) (hj : j < m) :
    ((Finset.range s).filter (fun i => mdBipartiteSlots a m i j)).card = b := by
  classical
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by
      rw [Nat.mul_zero, eq_comm, Nat.mul_eq_zero] at hs
      exact hs.resolve_right hm.ne'
    simp [mdBipartiteSlots, hb]
  have hap : 0 < a := Nat.pos_of_ne_zero ha
  let slots := (Finset.range (s*a)).filter (fun x => x ≡ j [MOD m])
  have hn : slots.card = b := by
    dsimp [slots]
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hm, hs]
    simp [Nat.mul_mod_left, Nat.mul_div_cancel _ hm]
  rw [← hn]
  symm
  apply Finset.card_nbij (fun e => e/a)
  · intro e he
    obtain ⟨hb, hmod⟩ := Finset.mem_filter.mp he
    have hq : e/a < s := (Nat.div_lt_iff_lt_mul hap).mpr (Finset.mem_range.mp hb)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, e%a, Nat.mod_lt _ hap, by
      have heq : e/a*a + e%a = e := by exact Nat.div_add_mod' _ _
      rw [heq]
      change e%m = j%m at hmod
      rwa [Nat.mod_eq_of_lt hj] at hmod⟩
  · intro x hx y hy he
    obtain ⟨_, hxm⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hym⟩ := Finset.mem_filter.mp hy
    have hxe : x/a*a+x%a = x := Nat.div_add_mod' _ _
    change x/a = y/a at he
    have hye : x/a*a+y%a = y := by rw [he]; exact Nat.div_add_mod' _ _
    have hmxy : (x/a*a+x%a)%m = (x/a*a+y%a)%m := by
      rw [hxe,hye]
      exact hxm.trans hym.symm
    have hr := mdSlot_unique ham (Nat.mod_lt x hap) (Nat.mod_lt y hap) hmxy
    rw [← hxe, ← hye, hr]
  · intro i hi
    obtain ⟨hiS, hAdj⟩ := Finset.mem_filter.mp hi
    obtain ⟨slot, hr, hm'⟩ := hAdj
    refine ⟨i*a+slot, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · have he := Nat.mul_le_mul_right a (Nat.succ_le_of_lt (Finset.mem_range.mp hiS))
      rw [Nat.succ_mul] at he
      omega
    · exact hm'.trans (Nat.mod_eq_of_lt hj).symm
    · change (i*a+slot)/a = i
      rw [Nat.mul_comm i a, Nat.mul_add_div hap, Nat.div_eq_of_lt hr, add_zero]

private theorem mdPathPower_degreeAfter {n d : ℕ} (v : Fin n) :
    mdDegreeIn (mdPathPower n d) (Finset.Ioi v) v = min d (n-1-v.val) := by
  classical
  let b : Fin n := ⟨min (v.val+d) (n-1), lt_of_le_of_lt (min_le_right _ _)
    (by have := v.isLt; omega)⟩
  unfold mdDegreeIn
  have hSet : (Finset.Ioi v).filter ((mdPathPower n d).Adj v) = Finset.Ioc v b := by
    ext w
    rw [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_Ioc]
    change (v.val < w.val ∧ ((v.val < w.val ∧ w.val-v.val ≤ d) ∨
      (w.val < v.val ∧ v.val-w.val ≤ d))) ↔
      (v.val < w.val ∧ w.val ≤ min (v.val+d) (n-1))
    have := w.isLt
    omega
  have hCard := congrArg Finset.card hSet
  rw [Fin.card_Ioc] at hCard
  dsimp [b] at hCard
  exact hCard.trans (by omega)

private theorem mdPathPower_degreeInterior {n d : ℕ} (v : Fin n)
    (hLeft : d ≤ v.val) (hRight : v.val+d < n) :
    mdDegreeIn (mdPathPower n d) Finset.univ v = 2*d := by
  classical
  have hSplit : mdDegreeIn (mdPathPower n d) Finset.univ v =
      mdDegreeIn (mdPathPower n d) (Finset.Iio v) v +
      mdDegreeIn (mdPathPower n d) (Finset.Ioi v) v := by
    unfold mdDegreeIn
    rw [← Finset.card_union_of_disjoint]
    · apply congrArg Finset.card
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      constructor
      · intro ha
        rcases lt_trichotomy w v with ht | he | ht
        · exact Or.inl ⟨ht,ha⟩
        · exact ((mdPathPower n d).irrefl (he ▸ ha)).elim
        · exact Or.inr ⟨ht,ha⟩
      · exact fun h => h.elim And.right And.right
    · apply Finset.disjoint_left.mpr
      intro w hw1 hw2
      have h1 := Finset.mem_Iio.mp (Finset.mem_filter.mp hw1).1
      have h2 := Finset.mem_Ioi.mp (Finset.mem_filter.mp hw2).1
      exact (not_lt_of_ge h1.le) h2
  rw [hSplit, mdPathPower_degreeBefore, mdPathPower_degreeAfter,
    min_eq_left hLeft, min_eq_left (by omega)]
  omega

private def mdIntervalEmbedding {n s : ℕ} (start : ℕ) (h : start+s ≤ n) :
    Fin s ↪ Fin n where
  toFun i := ⟨start+i.val, by have := i.isLt; omega⟩
  inj' := by intro i j he; apply Fin.ext; have h := congrArg Fin.val he; dsimp at h; omega

private theorem mdInterval_mem {n start s : ℕ} (h : start+s ≤ n) (v : Fin n) :
    v ∈ Finset.univ.map (mdIntervalEmbedding start h) ↔
      start ≤ v.val ∧ v.val < start+s := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    change start ≤ start+i.val ∧ start+i.val < start+s
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  · intro hv
    have hi : v.val-start < s := by omega
    refine ⟨⟨v.val-start,hi⟩,Finset.mem_univ _,Fin.ext ?_⟩
    change start+(v.val-start) = v.val
    omega

private theorem mdRowsFin {a m : ℕ} (hm : 0 < m) (ham : a ≤ m) (i : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter
      (fun j => mdBipartiteSlots a m i j.val)).card = a := by
  let f := Fin.valEmbedding (n := m)
  have h : (((Finset.univ : Finset (Fin m)).filter
      (fun j => mdBipartiteSlots a m i j.val)).map f) =
        (Finset.range m).filter (mdBipartiteSlots a m i) := by
    ext j
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Finset.mem_range.mpr x.isLt, (Finset.mem_filter.mp hx).2⟩
    · rintro ⟨hj,hs⟩
      exact ⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
  calc
    _ = _ := (Finset.card_map (f := f)).symm
    _ = a := by rw [h, mdSlots_row hm ham]

private theorem mdColumnsFin {a m s b : ℕ} (hm : 0 < m) (ham : a ≤ m)
    (hs : s*a = b*m) (j : Fin m) :
    ((Finset.univ : Finset (Fin s)).filter
      (fun i => mdBipartiteSlots a m i.val j.val)).card = b := by
  let f := Fin.valEmbedding (n := s)
  have h : (((Finset.univ : Finset (Fin s)).filter
      (fun i => mdBipartiteSlots a m i.val j.val)).map f) =
        (Finset.range s).filter (fun i => mdBipartiteSlots a m i j.val) := by
    ext i
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Finset.mem_range.mpr x.isLt, (Finset.mem_filter.mp hx).2⟩
    · rintro ⟨hi,ha⟩
      exact ⟨⟨i,Finset.mem_range.mp hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
  calc
    _ = _ := (Finset.card_map (f := f)).symm
    _ = b := by rw [h, mdSlots_column hm ham hs j.isLt]

private theorem mdCeil_mul_bounds (a h : ℕ) (ha : 0 < a) (hh : 0 < h) :
    let q := (a+h-1)/h
    0 < q ∧ a ≤ q*h ∧ (q-1)*h < a := by
  let q := (a+h-1)/h
  change 0 < q ∧ a ≤ q*h ∧ (q-1)*h < a
  have hlo : q*h ≤ a+h-1 := Nat.div_mul_le_self _ _
  have hhi : a+h-1 < (q+1)*h := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self q)
  rw [Nat.add_mul, Nat.one_mul] at hhi
  have hsum : 1 ≤ a+h := by omega
  have he : (a+h-1)+1 = a+h := Nat.sub_add_cancel hsum
  have ha' : a ≤ q*h := by
    by_contra! hc
    have hle := Nat.add_le_add_right (Nat.succ_le_of_lt hc) h
    omega
  have hq : 0 < q := Nat.pos_of_ne_zero fun hz => by
    have hzero : q*h = 0 := by rw [hz, Nat.zero_mul]
    exact (Nat.not_le_of_lt ha) (ha'.trans_eq hzero)
  have hmul : (q-1)*h+h = q*h := by
    calc
      (q-1)*h+h = ((q-1)+1)*h := by rw [Nat.add_mul,Nat.one_mul]
      _ = q*h := by rw [Nat.sub_add_cancel hq]
  have hl : (q-1)*h+h ≤ a+h-1 := hmul ▸ hlo
  have hl' := Nat.add_le_add_right hl 1
  rw [he] at hl'
  have hlast : (q-1)*h+1 ≤ a := by
    apply Nat.le_of_add_le_add_right (b := h)
    simpa only [Nat.add_assoc, Nat.add_comm h 1] using hl'
  exact ⟨hq,ha',Nat.lt_of_succ_le hlast⟩

private theorem mdTransport {I J : Type*} [Fintype I] [Fintype J]
    (supply : I → ℕ) (demand : J → ℕ)
    (hTotal : (∑ i, supply i) = ∑ j, demand j) :
    ∃ a : I → J → ℕ, (∀ i, ∑ j, a i j = supply i) ∧
      ∀ j, ∑ i, a i j = demand j := by
  classical
  let A := Σ i, Fin (supply i)
  let B := Σ j, Fin (demand j)
  have hCard : Fintype.card A = Fintype.card B := by simpa [A,B] using hTotal
  let e : A ≃ B := Fintype.equivOfCardEq hCard
  let a (i : I) (j : J) :=
    (Finset.univ.filter (fun x : Fin (supply i) => (e ⟨i,x⟩).1 = j)).card
  refine ⟨a, ?_, ?_⟩
  · intro i
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (supply i)))) (t := (Finset.univ : Finset J))
      (f := fun x => (e ⟨i,x⟩).1) (fun _ _ => Finset.mem_univ _)
    simpa [a] using h.symm
  · intro j
    let getRow (y : Fin (demand j)) : I := (e.symm ⟨j,y⟩).1
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (demand j)))) (t := (Finset.univ : Finset I))
      (f := getRow) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    unfold a
    apply Finset.card_bij (fun x hx => Fin.cast (by
      have he := (Finset.mem_filter.mp hx).2
      exact congrArg demand he) (e ⟨i,x⟩).2)
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hE : (⟨j, Fin.cast (congrArg demand hx') (e ⟨i,x⟩).2⟩ : B) =
          e ⟨i,x⟩ := by
        apply Sigma.ext hx'.symm
        exact (Fin.heq_ext_iff (congrArg demand hx'.symm)).mpr rfl
      simp only [getRow, hE, e.symm_apply_apply]
    · intro x hx y hy he
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hKey := hx'.trans hy'.symm
      have hE : e ⟨i,x⟩ = e ⟨i,y⟩ :=
        Sigma.ext hKey ((Fin.heq_ext_iff (congrArg demand hKey)).mpr
          (by simpa only [Fin.val_cast] using congrArg Fin.val he))
      have hEq := e.injective hE
      exact eq_of_heq (Sigma.mk.inj hEq).2
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      dsimp [getRow] at hy'
      cases hEq : e.symm ⟨j,y⟩ with
      | mk q x =>
        rw [hEq] at hy'
        change q = i at hy'
        subst q
        have hE : e ⟨i,x⟩ = ⟨j,y⟩ := by rw [← hEq,e.apply_symm_apply]
        refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · change (e ⟨i,x⟩).1 = j
          rw [hE]
        · apply Fin.ext
          change (e ⟨i,x⟩).2.val = y.val
          rw [hE]

private structure MdLayerPlan (d h r t s b : ℕ) where
  outgoing : Fin (t+1) → Fin (t+1) → ℕ
  incoming : Fin (t+1) → Fin (t+1) → ℕ
  support : ∀ i j, outgoing i j ≠ 0 → i.val < r ∧ i.val < j.val
  row : ∀ i, i.val < r → ∑ j, outgoing i j = d
  col : ∀ j, ∑ i, incoming i j =
    if j.val < r then j.val*h else j.val*h-d
  balance : ∀ i j, (if i.val = t then b else s)*outgoing i j =
    incoming i j*(if j.val = t then b else s)
  capacity : ∀ i j, outgoing i j ≤ if j.val = t then b else s

private theorem mdTri_pos_le {t d h : ℕ} (ht : 0 < t)
    (hUpper : 2*d ≤ t*h) (hLower : (t-1)*h < 2*d) :
    let T := ∑ j ∈ Finset.range t, j
    let D := t*d-h*T
    0 < D ∧ D ≤ d ∧ 2*D = t*(2*d-(t-1)*h) := by
  let T := ∑ j ∈ Finset.range t, j
  let D := t*d-h*T
  change 0 < D ∧ D ≤ d ∧ 2*D = t*(2*d-(t-1)*h)
  have hT : T*2 = t*(t-1) := Finset.sum_range_id_mul_two t
  have hMul := Nat.mul_lt_mul_of_pos_left hLower ht
  have he : 2*(h*T) = t*((t-1)*h) := by
    calc
      _ = h*(T*2) := by ring
      _ = _ := by rw [hT]; ring
  have hsmall : h*T < t*d := by
    rw [← he, show t*(2*d) = 2*(t*d) by ring] at hMul
    omega
  have hDecomp : D+h*T = t*d := Nat.sub_add_cancel hsmall.le
  have hE : 2*D = t*(2*d-(t-1)*h) := by
    rw [Nat.mul_sub_left_distrib t (2*d) ((t-1)*h), ← he, show t*(2*d) = 2*(t*d) by ring]
    omega
  refine ⟨Nat.sub_pos_of_lt hsmall, ?_, hE⟩
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  have hTsub : t = (t-1)+1 := (Nat.sub_add_cancel ht).symm
  have hh := Nat.mul_le_mul_right (t-1) hUpper
  have hL : 2*D + t*((t-1)*h) = 2*(t*d) := by omega
  have hh' : 2*(t*d) ≤ 2*d + t*((t-1)*h) := by
    have h1 : t*d = (t-1)*d+d := by conv_lhs => rw [hTsub]; rw [Nat.add_mul,Nat.one_mul]
    rw [h1]
    linarith only [show (2*d)*(t-1) ≤ (t*h)*(t-1) from hh]
  omega

private structure MdLayerLayout (n d r t : ℕ) (size : Fin (t+1) → ℕ) where
  core : ℕ
  coreFits : core ≤ n
  place : ∀ i, Fin (size i) ↪ Fin n
  separate : ∀ i j, i ≠ j → ∀ x y, place i x ≠ place j y
  interior : ∀ i, r ≤ i.val → ∀ x, d ≤ (place i x).val ∧ (place i x).val+d < core
  exterior : ∀ i, i.val < r → ∀ x, core ≤ (place i x).val
  exhaust : ∀ v, core ≤ v.val → ∃ i, i.val < r ∧ ∃ x, place i x = v
  order : ∀ i j, i.val < r → i.val < j.val → ∀ x y, place j y < place i x

private noncomputable def mdLayerVertices {n d r t : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (i : Fin (t+1)) : Finset (Fin n) :=
  Finset.univ.map (layout.place i)

private theorem mdLayerVertices_card {n d r t : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (i : Fin (t+1)) :
    (mdLayerVertices layout i).card = size i := by
  simp [mdLayerVertices]

private theorem mdLayerVertices_disjoint {n d r t : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) :
    (↑(Finset.univ : Finset (Fin (t+1))) : Set (Fin (t+1))).PairwiseDisjoint
      (mdLayerVertices layout) := by
  intro i _ j _ hne
  apply Finset.disjoint_left.mpr
  intro v hi hj
  obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hi
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hj
  exact layout.separate i j hne x y (hx.trans hy.symm)

private noncomputable def mdLinks {n d r t s b : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (i : Fin (t+1)) (x : Fin (size i)) (j : Fin (t+1)) : Finset (Fin n) :=
  (Finset.univ.filter (fun y : Fin (size j) =>
    mdBipartiteSlots (plan.outgoing i j) (size j) x.val y.val)).map (layout.place j)

private theorem mdLinks_mem {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (i : Fin (t+1)) (x : Fin (size i)) (j : Fin (t+1)) (v : Fin n) :
    v ∈ mdLinks layout plan i x j ↔
      ∃ y : Fin (size j), mdBipartiteSlots (plan.outgoing i j) (size j) x.val y.val ∧
        layout.place j y = v := by
  simp only [mdLinks, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mdLinks_card {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (hSize : ∀ j, size j = if j.val = t then b else s)
    (hPos : ∀ j, 0 < size j) (i : Fin (t+1)) (x : Fin (size i)) (j : Fin (t+1)) :
    (mdLinks layout plan i x j).card = plan.outgoing i j := by
  rw [mdLinks, Finset.card_map]
  exact mdRowsFin (hPos _) (by rw [hSize]; exact plan.capacity _ _) _

private theorem mdLinks_order {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (i : Fin (t+1)) (x : Fin (size i)) (j : Fin (t+1)) (v : Fin n)
    (hv : v ∈ mdLinks layout plan i x j) : v < layout.place i x := by
  obtain ⟨y,⟨slot,hSlot,_⟩,rfl⟩ := (mdLinks_mem layout plan i x j v).mp hv
  obtain ⟨hLow, hOrder⟩ := plan.support i j (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hSlot))
  exact layout.order i j hLow hOrder x y

private theorem mdLinks_disjoint {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (i : Fin (t+1)) (x : Fin (size i)) :
    (↑(Finset.univ : Finset (Fin (t+1))) : Set (Fin (t+1))).PairwiseDisjoint
      (mdLinks layout plan i x) := by
  intro j hj k hk hne
  apply (mdLayerVertices_disjoint layout hj hk hne).mono
  · intro v hv
    obtain ⟨y, _, hy⟩ := (mdLinks_mem layout plan i x j v).mp hv
    exact Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy⟩
  · intro v hv
    obtain ⟨y, _, hy⟩ := (mdLinks_mem layout plan i x k v).mp hv
    exact Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy⟩

private noncomputable def mdLayerPred {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (v : Fin n) : Finset (Fin n) := by
  classical
  by_cases hv : v.val < layout.core
  · exact (Finset.Iio v).filter (fun w => v.val-w.val ≤ d)
  · let ex := layout.exhaust v (Nat.le_of_not_gt hv)
    let i := ex.choose
    let x := ex.choose_spec.2.choose
    exact Finset.univ.biUnion (mdLinks layout plan i x)

private theorem mdLayerPred_core {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (v : Fin n) (hv : v.val < layout.core) :
    mdLayerPred layout plan v = (Finset.Iio v).filter (fun w => v.val-w.val ≤ d) := by
  classical
  unfold mdLayerPred
  simp [hv]

private theorem mdLayerPred_outer {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (i : Fin (t+1)) (hi : i.val < r) (x : Fin (size i)) :
    mdLayerPred layout plan (layout.place i x) =
      Finset.univ.biUnion (mdLinks layout plan i x) := by
  classical
  let v := layout.place i x
  have hv : ¬ v.val < layout.core := Nat.not_lt_of_ge (layout.exterior i hi x)
  let ex := layout.exhaust v (Nat.le_of_not_gt hv)
  let i' := ex.choose
  let x' := ex.choose_spec.2.choose
  have he : layout.place i' x' = v := ex.choose_spec.2.choose_spec
  have hI : i' = i := by
    by_contra hd
    exact layout.separate i' i hd x' x he
  change mdLayerPred layout plan v = _
  unfold mdLayerPred
  simp only [dif_neg hv]
  change Finset.univ.biUnion (mdLinks layout plan i' x') = _
  have aux {j : Fin (t+1)} (y : Fin (size j))
      (hj : j = i) (hy : layout.place j y = layout.place i x) :
      Finset.univ.biUnion (mdLinks layout plan j y) =
        Finset.univ.biUnion (mdLinks layout plan i x) := by
    subst j
    rw [(layout.place i).injective hy]
  exact aux x' hI he

private theorem mdLayerPred_inIio {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b) (v : Fin n) :
    mdLayerPred layout plan v ⊆ Finset.Iio v := by
  classical
  intro w hw
  by_cases hv : v.val < layout.core
  · rw [mdLayerPred_core layout plan _ hv] at hw
    exact (Finset.mem_filter.mp hw).1
  · obtain ⟨i,hi,x,rfl⟩ := layout.exhaust v (Nat.le_of_not_gt hv)
    rw [mdLayerPred_outer layout plan i hi x] at hw
    obtain ⟨j,_,hm⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_Iio.mpr (mdLinks_order layout plan i x j w hm)

private theorem mdLayerPred_mincard {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (hSize : ∀ j, size j = if j.val = t then b else s)
    (hPos : ∀ j, 0 < size j) (hCore : d ≤ layout.core) (v : Fin n) :
    (mdLayerPred layout plan v).card = min d v.val := by
  classical
  by_cases hv : v.val < layout.core
  · rw [mdLayerPred_core layout plan _ hv, ← mdPathPower_degreeBefore (d := d) v]
    unfold mdDegreeIn
    apply congrArg Finset.card
    ext w
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Iio]
    change (w.val < v.val ∧ v.val-w.val ≤ d) ↔
      (w.val < v.val ∧ ((v.val < w.val ∧ w.val-v.val ≤ d) ∨
        (w.val < v.val ∧ v.val-w.val ≤ d)))
    omega
  · obtain ⟨i,hi,x,rfl⟩ := layout.exhaust v (Nat.le_of_not_gt hv)
    rw [mdLayerPred_outer layout plan i hi x, Finset.card_biUnion (mdLinks_disjoint layout plan i x)]
    simp_rw [mdLinks_card layout plan hSize hPos]
    rw [plan.row i hi, min_eq_left (hCore.trans (layout.exterior i hi x))]

private noncomputable def mdIncomingLinks {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (i j : Fin (t+1)) (y : Fin (size j)) : Finset (Fin n) :=
  (Finset.univ.filter (fun x : Fin (size i) =>
    mdBipartiteSlots (plan.outgoing i j) (size j) x.val y.val)).map (layout.place i)

private theorem mdIncomingLinks_card {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (hSize : ∀ j, size j = if j.val = t then b else s)
    (hPos : ∀ j, 0 < size j) (i j : Fin (t+1)) (y : Fin (size j)) :
    (mdIncomingLinks layout plan i j y).card = plan.incoming i j := by
  rw [mdIncomingLinks, Finset.card_map]
  refine mdColumnsFin (hPos j) ?_ ?_ y
  · rw [hSize]
    exact plan.capacity _ _
  · rw [hSize i, hSize j]
    exact plan.balance _ _

private theorem mdIncoming_outer {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (hSize : ∀ j, size j = if j.val = t then b else s)
    (hPos : ∀ j, 0 < size j) (j : Fin (t+1)) (y : Fin (size j)) :
    (Finset.univ.filter (fun w : Fin n =>
      layout.core ≤ w.val ∧ layout.place j y ∈ mdLayerPred layout plan w)).card =
      ∑ i, plan.incoming i j := by
  classical
  have hEq : (Finset.univ.filter (fun w : Fin n =>
      layout.core ≤ w.val ∧ layout.place j y ∈ mdLayerPred layout plan w)) =
      Finset.univ.biUnion (fun i => mdIncomingLinks layout plan i j y) := by
    ext w
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, hw, hPred⟩
      obtain ⟨i,hi,x,rfl⟩ := layout.exhaust w hw
      rw [mdLayerPred_outer layout plan i hi x] at hPred
      obtain ⟨k,_,hLink⟩ := Finset.mem_biUnion.mp hPred
      obtain ⟨z,hSlot,hz⟩ := (mdLinks_mem layout plan i x k _).mp hLink
      have he : k = j := by
        by_contra hn
        exact layout.separate k j hn z y hz
      subst k
      have hzy := (layout.place j).injective hz
      subst z
      exact ⟨i,Finset.mem_univ _,Finset.mem_map.mpr
        ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSlot⟩,rfl⟩⟩
    · rintro ⟨i,_,hi⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
      have hSlot := (Finset.mem_filter.mp hx).2
      have hNZ : plan.outgoing i j ≠ 0 := by
        obtain ⟨p, hp, _⟩ := hSlot
        omega
      have hLow := (plan.support i j hNZ).1
      refine ⟨Finset.mem_univ _,layout.exterior i hLow x,?_⟩
      rw [mdLayerPred_outer layout plan i hLow x]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        (mdLinks_mem layout plan i x j _).mpr ⟨y,hSlot,rfl⟩⟩
  rw [hEq, Finset.card_biUnion]
  · simp_rw [mdIncomingLinks_card layout plan hSize hPos]
  · intro i hi k hk hne
    apply (mdLayerVertices_disjoint layout hi hk hne).mono
    all_goals
      intro v hv
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩

private theorem mdIncoming_core {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (j : Fin (t+1)) (y : Fin (size j)) :
    (Finset.univ.filter (fun w : Fin n =>
      w.val < layout.core ∧ layout.place j y ∈ mdLayerPred layout plan w)).card =
        if j.val < r then 0 else d := by
  classical
  let v := layout.place j y
  let incoming := Finset.univ.filter (fun w : Fin n =>
    w.val < layout.core ∧ v ∈ mdLayerPred layout plan w)
  change incoming.card = _
  by_cases hLow : j.val < r
  · rw [ite_eq_left hLow]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := (Finset.mem_filter.mp hw).2
    have hv := layout.exterior j hLow y
    have hvw := Finset.mem_Iio.mp (mdLayerPred_inIio layout plan w h.2)
    change v.val < w.val at hvw
    omega
  · rw [ite_eq_right hLow]
    have hInt := layout.interior j (Nat.le_of_not_gt hLow) y
    let last : Fin n := ⟨v.val+d, hInt.2.trans_le layout.coreFits⟩
    have hEq : incoming = Finset.Ioc v last := by
      ext w
      rw [Finset.mem_Ioc]
      change w ∈ Finset.univ.filter _ ↔ _
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, hwCore, hwPred⟩
        rw [mdLayerPred_core layout plan w hwCore] at hwPred
        obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hwPred
        have hlt := Finset.mem_Iio.mp hv
        change v.val < w.val at hlt
        change v.val < w.val ∧ w.val ≤ v.val+d
        exact ⟨hlt, by omega⟩
      · rintro ⟨hlt,hle⟩
        change v.val < w.val at hlt
        change w.val ≤ v.val+d at hle
        have hc : w.val < layout.core := hle.trans_lt hInt.2
        refine ⟨Finset.mem_univ _,hc,?_⟩
        rw [mdLayerPred_core layout plan w hc]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hlt,by omega⟩
    rw [hEq, Fin.card_Ioc]
    change v.val+d-v.val = d
    omega

private theorem mdLayer_graph {n d r t s b h : ℕ} {size : Fin (t+1) → ℕ}
    (layout : MdLayerLayout n d r t size) (plan : MdLayerPlan d h r t s b)
    (hSize : ∀ j, size j = if j.val = t then b else s)
    (hPos : ∀ j, 0 < size j) (hCore : d ≤ layout.core)
    (hHigh : ∀ j : Fin (t+1), r ≤ j.val → d ≤ j.val*h) :
    ∃ G : SimpleGraph (Fin n), mdMaximalDegenerate G d ∧
      ∀ j x, mdDegreeIn G Finset.univ (layout.place j x) = d+j.val*h := by
  classical
  let pred := mdLayerPred layout plan
  let G := mdFromPredecessors pred
  have hI := mdLayerPred_inIio layout plan
  have hP := mdLayerPred_mincard layout plan hSize hPos hCore
  refine ⟨G, mdMax_of_orderedDegree (fun v => (mdPredecessor_degreeBefore pred hI v).trans (hP v)), ?_⟩
  intro j y
  let v := layout.place j y
  have hDv : d ≤ v.val := by
    by_cases h : j.val < r
    · exact hCore.trans (layout.exterior j h y)
    · exact (layout.interior j (Nat.le_of_not_gt h) y).1
  have hSum :
      (Finset.univ.filter (fun w => v ∈ pred w)).card =
        (Finset.univ.filter (fun w => w.val < layout.core ∧ v ∈ pred w)).card +
        (Finset.univ.filter (fun w => layout.core ≤ w.val ∧ v ∈ pred w)).card := by
    rw [← Finset.card_union_of_disjoint]
    · apply congrArg Finset.card
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hv
        rcases lt_or_ge w.val layout.core with h | h
        · exact Or.inl ⟨h,hv⟩
        · exact Or.inr ⟨h,hv⟩
      · exact fun h => h.elim And.right And.right
    · apply Finset.disjoint_left.mpr
      intro w h1 h2
      exact (Nat.not_le_of_lt (Finset.mem_filter.mp h1).2.1) (Finset.mem_filter.mp h2).2.1
  change mdDegreeIn G Finset.univ v = _
  rw [mdPredecessor_degree pred hI, hP, min_eq_left hDv, hSum]
  change d + ((Finset.univ.filter (fun w => w.val < layout.core ∧ v ∈ pred w)).card +
    (Finset.univ.filter (fun w => layout.core ≤ w.val ∧ v ∈ pred w)).card) = _
  rw [mdIncoming_core layout plan j y, mdIncoming_outer layout plan hSize hPos j y, plan.col j]
  by_cases hj : j.val < r
  · simp [hj]
  · rw [ite_eq_right hj, ite_eq_right hj]
    have hd := hHigh j (Nat.le_of_not_gt hj)
    omega

private def mdLayerSize (t s b : ℕ) (j : Fin (t+1)) : ℕ := if j.val = t then b else s

private theorem mdLayout_exists {d r t s b ρ : ℕ} (hrt : r ≤ t) (hs : 0 < s) (hb : 0 < b) :
    let C := (t-r)*s+b+2*d+ρ
    let n := C+r*s
    ∃ layout : MdLayerLayout n d r t (mdLayerSize t s b), layout.core = C := by
  let C := (t-r)*s+b+2*d+ρ
  let n := C+r*s
  let size := mdLayerSize t s b
  let start (i : Fin (t+1)) := if i.val < r then C+(r-1-i.val)*s else d+(i.val-r)*s
  have hSizeLow {i : Fin (t+1)} (hi : i.val < t) : size i = s := by
    simp [size,mdLayerSize,hi.ne]
  have hFit (i : Fin (t+1)) : start i + size i ≤ n := by
    have hi : i.val ≤ t := Nat.le_of_lt_succ i.isLt
    by_cases hLow : i.val < r
    · have hm : (r-1-i.val+1)*s ≤ r*s :=
        Nat.mul_le_mul_right s (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      rw [hSizeLow (lt_of_lt_of_le hLow hrt)]
      simp only [start,ite_eq_left hLow,n]
      omega
    · change start i + size i ≤ C+r*s
      simp only [start,ite_eq_right hLow]
      by_cases he : i.val = t
      · have hLast : size i = b := if_pos he
        rw [hLast, he]
        change d+(t-r)*s+b ≤ (t-r)*s+b+2*d+ρ+r*s
        omega
      · have hm : (i.val-r+1)*s ≤ (t-r)*s :=
          Nat.mul_le_mul_right s (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hm
        rw [hSizeLow (lt_of_le_of_ne hi he)]
        dsimp [C]
        omega
  let P (i : Fin (t+1)) := mdIntervalEmbedding (start i) (hFit i)
  have hSep (i j : Fin (t+1)) (hij : i.val < j.val) :
      start j+size j ≤ start i ∨ start i+size i ≤ start j := by
    have hiT : i.val < t := lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
    rw [hSizeLow hiT]
    by_cases hi : i.val < r
    · left
      by_cases hj : j.val < r
      · rw [hSizeLow (lt_of_lt_of_le hj hrt)]
        simp only [start,ite_eq_left hi,ite_eq_left hj]
        have hm : (r-1-j.val+1)*s ≤ (r-1-i.val)*s :=
          Nat.mul_le_mul_right s (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hm
        omega
      · have hC : start j + size j ≤ C := by
          simp only [start,ite_eq_right hj]
          by_cases he : j.val = t
          · simp [size,mdLayerSize,he,C]
            omega
          · rw [hSizeLow (lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) he)]
            have hm : (j.val-r+1)*s ≤ (t-r)*s := Nat.mul_le_mul_right s (by omega)
            rw [Nat.add_mul,Nat.one_mul] at hm
            dsimp [C]
            omega
        exact hC.trans (by simp [start,hi])
    · right
      have hj : ¬ j.val < r := by omega
      simp only [start,ite_eq_right hi,ite_eq_right hj]
      have hm : (i.val-r+1)*s ≤ (j.val-r)*s := Nat.mul_le_mul_right s (by omega)
      rw [Nat.add_mul,Nat.one_mul] at hm
      omega
  refine ⟨{
    core := C
    coreFits := Nat.le_add_right _ _
    place := P
    separate := ?_
    interior := ?_
    exterior := ?_
    exhaust := ?_
    order := ?_ }, rfl⟩
  · intro i j hne x y he
    have hx : x.val < size i := x.isLt
    have hy : y.val < size j := y.isLt
    have hv := congrArg Fin.val he
    change start i+x.val = start j+y.val at hv
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · rcases hSep i j h with hh | hh <;> omega
    · rcases hSep j i h with hh | hh <;> omega
  · intro i hi x
    change d ≤ start i + x.val ∧ start i+x.val+d < C
    have hni : ¬i.val < r := Nat.not_lt_of_ge hi
    have hx : x.val < size i := x.isLt
    simp only [start,ite_eq_right hni]
    constructor
    · omega
    · by_cases he : i.val = t
      · have hLast : size i = b := if_pos he
        rw [hLast] at hx
        rw [he]
        change d+(t-r)*s+x.val+d < (t-r)*s+b+2*d+ρ
        omega
      · rw [hSizeLow (lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) he)] at hx
        have hm : (i.val-r+1)*s ≤ (t-r)*s := Nat.mul_le_mul_right s (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hm
        dsimp [C]
        omega
  · intro i hi x
    change C ≤ start i+x.val
    simp only [start, ite_eq_left hi]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · intro v hv
    let q := (v.val-C)/s
    have hq : q < r := by
      apply (Nat.div_lt_iff_lt_mul hs).mpr
      have hn := v.isLt
      change v.val < C+r*s at hn
      omega
    have hr : 0 < r := (Nat.zero_le q).trans_lt hq
    have hPred : r-1 < r := Nat.sub_lt hr (by decide)
    have hIndex : r-1-q < r := (Nat.sub_le _ _).trans_lt hPred
    let i : Fin (t+1) := ⟨r-1-q, Nat.lt_succ_of_le (hIndex.le.trans hrt)⟩
    have hi : i.val < r := hIndex
    let x : Fin (size i) := ⟨(v.val-C)%s, by
      rw [hSizeLow (lt_of_lt_of_le hi hrt)]
      exact Nat.mod_lt _ hs⟩
    refine ⟨i,hi,x,Fin.ext ?_⟩
    change start i + x.val = v.val
    rw [show start i = C+q*s by
      simp only [start,ite_eq_left hi]
      have he : r-1-i.val = q := by dsimp [i]; omega
      rw [he]]
    have he := Nat.div_add_mod' (v.val-C) s
    change C+q*s+(v.val-C)%s = v.val
    change q*s+(v.val-C)%s = v.val-C at he
    omega
  · intro i j hi hij x y
    change start j+y.val < start i+x.val
    have hy : y.val < size j := y.isLt
    rcases hSep i j hij with he | he
    · omega
    · have hx : x.val < size i := x.isLt
      have hs' := hSizeLow (lt_of_lt_of_le hi hrt)
      exfalso
      by_cases hj : j.val < r
      · simp only [start,ite_eq_left hi,ite_eq_left hj,hs'] at he
        have hM := Nat.mul_le_mul_right s (show r-1-j.val ≤ r-1-i.val by omega)
        omega
      · have hJ : start j+size j ≤ C := by
          simp only [start,ite_eq_right hj]
          by_cases ht : j.val = t
          · simp [size,mdLayerSize,ht,C]
            omega
          · rw [hSizeLow (lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) ht)]
            have hm : (j.val-r+1)*s ≤ (t-r)*s := Nat.mul_le_mul_right s (by omega)
            rw [Nat.add_mul,Nat.one_mul] at hm
            dsimp [C]
            omega
        have hiC : C ≤ start i := by simp [start,hi]
        omega

private theorem mdColumn_total {d h r t D : ℕ} (hrt : r ≤ t)
    (hHigh : ∀ j : ℕ, r ≤ j → d ≤ j*h)
    (hD : D+h*(∑ j ∈ Finset.range t, j) = t*d) :
    (∑ j : Fin (t+1), if j.val = t then D
      else if j.val < r then j.val*h else j.val*h-d) = r*d := by
  let f (j : ℕ) := if j < r then j*h else j*h-d
  let cut (j : ℕ) := if j < r then 0 else d
  have hTerm (j : ℕ) : f j + cut j = j*h := by
    by_cases hj : j < r
    · simp [f, cut, hj]
    · simp [f, cut, hj, Nat.sub_add_cancel (hHigh j (Nat.le_of_not_gt hj))]
  have hCut : (∑ j ∈ Finset.range t, cut j) = (t-r)*d := by
    have hLeft : (∑ j ∈ Finset.range r, cut j) = 0 :=
      Finset.sum_eq_zero fun j hj => if_pos (Finset.mem_range.mp hj)
    have hRightTerm (j : ℕ) : cut (r+j) = d :=
      if_neg (Nat.not_lt_of_ge (Nat.le_add_right r j))
    have hRight : (∑ j ∈ Finset.range (t-r), cut (r+j)) = (t-r)*d := by
      simp [hRightTerm]
    calc
      _ = ∑ j ∈ Finset.range (r+(t-r)), cut j := by rw [Nat.add_sub_of_le hrt]
      _ = _ := by rw [Finset.sum_range_add, hLeft, hRight, Nat.zero_add]
  have hSum : (∑ j ∈ Finset.range t, f j) + (t-r)*d =
      h*(∑ j ∈ Finset.range t, j) := by
    rw [← hCut, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (hTerm j).trans (Nat.mul_comm j h)
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j = t then D else f j), Finset.sum_range_succ]
  simp only [ite_true]
  have hInit : (∑ j ∈ Finset.range t, if j = t then D else f j) =
      ∑ j ∈ Finset.range t, f j :=
    Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_range.mp hj).ne
  rw [hInit]
  have hSplit : t*d = r*d+(t-r)*d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hrt]
  omega

private theorem mdPlan_exists {d h r t D φ σ : ℕ} (hr : 0 < r) (hrt : r ≤ t)
    (hLow : (r-1)*h < d) (hHigh : ∀ j : ℕ, r ≤ j → d ≤ j*h)
    (hD : D+h*(∑ j ∈ Finset.range t, j) = t*d) (hDd : D ≤ d)
    (hφ : φ = t*h-d) (hSmall : d ≤ φ*σ) (hLast : D ≤ D*σ) :
    Nonempty (MdLayerPlan d h r t (φ*σ) (D*σ)) := by
  classical
  let I := Fin (t+1)
  let quota (i : I) := if i.val < r then d else 0
  let need (j : I) := if j.val = t then D else if j.val < r then j.val*h else j.val*h-d
  let last : I := ⟨t, by omega⟩
  let endLow : I := ⟨r-1, by omega⟩
  let source (j : I) : I := if j = last then endLow else ⟨j.val-1, by omega⟩
  let fixed (i j : I) := if (j = last ∨ j.val < r) ∧ source j = i then need j else 0
  have hQuota : (∑ i, quota i) = r*d := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < r then d else 0)]
    calc
      _ = ∑ i ∈ Finset.range (r+(t+1-r)), if i < r then d else 0 := by
        rw [Nat.add_sub_of_le (show r ≤ t+1 by omega)]
      _ = _ := by
        rw [Finset.sum_range_add]
        have hTerm (i : ℕ) : ¬ r+i < r := by omega
        simp [Finset.sum_ite_of_true, Finset.mem_range, hTerm]
  have hNeed : (∑ j, need j) = r*d := mdColumn_total hrt hHigh hD
  have hFixedCol (j : I) : (∑ i, fixed i j) =
      if j = last ∨ j.val < r then need j else 0 := by
    by_cases hj : j = last ∨ j.val < r
    · simp only [fixed, hj, true_and, ite_true]
      rw [Finset.sum_eq_single (source j) (fun i _ hi => if_neg (Ne.symm hi)) (by simp)]
      simp
    · simp [fixed, hj]
  have hFixedSupport (i j : I) (hne : fixed i j ≠ 0) : i.val < r ∧ i.val < j.val := by
    by_cases hj : j = last
    · have hi : i = endLow := by
        by_contra hni
        exact hne (by simp [fixed, source, hj, Ne.symm hni])
      subst i
      subst j
      change r-1 < r ∧ r-1 < t
      omega
    · have hcond : j.val < r ∧ source j = i := by
        by_contra hc
        exact hne (by simp [fixed, hj, hc])
      have hv : i.val = j.val-1 := by
        rw [← hcond.2]
        simp [source, hj]
      have hp : 0 < j.val := by
        by_contra! hp
        have hz : j.val = 0 := by omega
        have ht : t ≠ 0 := by omega
        exact hne (by simp [fixed, need, hz, Ne.symm ht])
      omega
  have hFixedRow (i : I) : (∑ j, fixed i j) ≤ quota i := by
    by_cases hi : i.val < r
    · have hp : (i.val+1)*h < d ∨ i = endLow := by
        by_cases he : i.val+1 < r
        · exact Or.inl ((Nat.mul_le_mul_right h (show i.val+1 ≤ r-1 by omega)).trans_lt hLow)
        · exact Or.inr (Fin.ext (by change i.val = r-1; omega))
      let dst : I := if i = endLow then last else ⟨i.val+1, by omega⟩
      have hOnly (j : I) (hNonzero : fixed i j ≠ 0) : j = dst := by
        have hc : (j = last ∨ j.val < r) ∧ source j = i := by
          by_contra hnc
          exact hNonzero (if_neg hnc)
        rcases hc.1 with hj | hj
        · have he : i = endLow := by simpa [source, hj] using hc.2.symm
          simp [dst, he, hj]
        · have hjt : j ≠ last := fun e => by
            have hv := congrArg Fin.val e
            change j.val = t at hv
            omega
          have hv : i.val = j.val-1 := by
            rw [← hc.2]
            simp [source, hjt]
          have hh := hFixedSupport i j hNonzero
          have hne : i ≠ endLow := fun e => by
            have he := congrArg Fin.val e
            change i.val = r-1 at he
            omega
          apply Fin.ext
          simp [dst, hne]
          omega
      rw [Finset.sum_eq_single dst (fun j _ hj => by by_contra hh; exact hj (hOnly j hh))
        (by simp), show quota i = d by simp [quota,hi]]
      by_cases he : i = endLow
      · simpa [dst, he, fixed, need, last, source] using hDd
      · have hh := hp.resolve_right he
        have hi' : i.val+1 < r := by
          by_contra! hn
          exact he (Fin.ext (by change i.val = r-1; omega))
        have hdt : dst.val = i.val+1 := by simp [dst, he]
        have hne : i.val+1 ≠ t := by omega
        exact (show fixed i dst ≤ need dst by unfold fixed; split <;> omega).trans
          (by simpa [need, hdt, hi', hne] using hh.le)
    · simp only [quota, if_neg hi]
      exact le_of_eq (Finset.sum_eq_zero fun j _ => by
        by_contra hh
        exact hi (hFixedSupport i j hh).1)
  let supply (i : I) := quota i - ∑ j, fixed i j
  let demand (j : I) := need j - ∑ i, fixed i j
  have hFixedLe (j : I) : (∑ i, fixed i j) ≤ need j := by
    rw [hFixedCol]
    split <;> omega
  have hTotal : (∑ i, supply i) = ∑ j, demand j := by
    simp only [supply, demand]
    rw [Finset.sum_tsub_distrib _ (fun i _ => hFixedRow i),
      Finset.sum_tsub_distrib _ (fun j _ => hFixedLe j), hQuota, hNeed, Finset.sum_comm]
  obtain ⟨add, hRow, hCol⟩ := mdTransport supply demand hTotal
  let out (i j : I) := fixed i j + add i j
  let inc (i j : I) := if j = last then if i = endLow then φ else 0 else out i j
  have hOutRow (i : I) : (∑ j, out i j) = quota i := by
    simp only [out, Finset.sum_add_distrib, hRow, supply]
    exact (Nat.add_sub_of_le (hFixedRow i))
  have hOutCol (j : I) : (∑ i, out i j) = need j := by
    simp only [out, Finset.sum_add_distrib, hCol, demand]
    exact (Nat.add_sub_of_le (hFixedLe j))
  have hAddSupport (i j : I) (hne : add i j ≠ 0) :
      i.val < r ∧ r ≤ j.val ∧ j ≠ last := by
    have ha : add i j ≤ supply i := (Finset.single_le_sum (f := add i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (hRow i)
    have hb : add i j ≤ demand j := (Finset.single_le_sum (f := fun x => add x j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (hCol j)
    have hi : i.val < r := by
      by_contra hh
      simp [supply, quota, hh] at ha
      exact hne ha
    have hj : ¬ (j = last ∨ j.val < r) := by
      intro hh
      simp [demand, hFixedCol, hh] at hb
      exact hne hb
    exact ⟨hi, Nat.le_of_not_gt (fun h => hj (Or.inr h)), fun h => hj (Or.inl h)⟩
  have hOutLast (i : I) : out i last = if i = endLow then D else 0 := by
    have hz : add i last = 0 := by
      by_contra hh
      exact (hAddSupport i last hh).2.2 rfl
    simp [out, fixed, hz, source, need, last, eq_comm]
  refine ⟨⟨out, inc, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hout
    by_cases hf : fixed i j = 0
    · have ha := hAddSupport i j (by simpa [out, hf] using hout)
      exact ⟨ha.1, lt_of_lt_of_le ha.1 ha.2.1⟩
    · exact hFixedSupport i j hf
  · intro i hi
    simpa [quota, hi] using hOutRow i
  · intro j
    by_cases hj : j = last
    · subst j
      have hNot : ¬ (last : I).val < r := by change ¬ t < r; omega
      simp [inc, hNot, hφ, last]
    · have hNot : j.val ≠ t := fun h => hj (Fin.ext h)
      simpa [inc, hj, need, hNot] using hOutCol j
  · intro i j
    by_cases hj : j = last
    · subst j
      rw [hOutLast]
      by_cases hi : i = endLow
      · subst i
        have hne : (endLow : I).val ≠ t := by change r-1 ≠ t; omega
        simp [inc, hne, last]
        ring
      · simp [inc, hi, last]
    · have hNot : j.val ≠ t := fun h => hj (Fin.ext h)
      by_cases hi : i.val = t
      · have hi' : ¬ i.val < r := by omega
        have hz : out i j = 0 := by
          have hh : out i j ≤ quota i :=
            (Finset.single_le_sum (f := out i) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ j)).trans_eq (hOutRow i)
          simpa [quota, hi', Nat.le_zero] using hh
        simp [inc, hj, hNot, hz]
      · simp [inc, hj, hNot, hi, Nat.mul_comm]
  · intro i j
    by_cases hj : j = last
    · subst j
      rw [hOutLast]
      split <;> simpa [last] using (show D ≤ D*σ from hLast)
    · have hNot : j.val ≠ t := fun h => hj (Fin.ext h)
      have hh : out i j ≤ quota i :=
        (Finset.single_le_sum (f := out i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans_eq (hOutRow i)
      have hq : quota i ≤ d := by unfold quota; split <;> omega
      simpa [hNot] using hh.trans (hq.trans hSmall)

private theorem mdSpread_of_plan {d k r t s b ρ : ℕ} (hrt : r ≤ t)
    (hb : 0 < b) (hbs : b ≤ s)
    (plan : MdLayerPlan d (k+1) r t s b)
    (hHigh : ∀ j : ℕ, r ≤ j → d ≤ j*(k+1)) :
    let n := t*s+b+2*d+ρ
    ∃ G : SimpleGraph (Fin n), mdMaximalDegenerate G d ∧ mdSpread G k ≤ s+2*d+ρ := by
  classical
  let C := (t-r)*s+b+2*d+ρ
  let n := C+r*s
  have hn : n = t*s+b+2*d+ρ := by
    have hMul : t*s = (t-r)*s+r*s := by rw [← Nat.add_mul, Nat.sub_add_cancel hrt]
    change (t-r)*s+b+2*d+ρ+r*s = _
    omega
  change ∃ G : SimpleGraph (Fin (t*s+b+2*d+ρ)), _
  rw [← hn]
  obtain ⟨layout, hCore⟩ := mdLayout_exists (d := d) (ρ := ρ) hrt (hb.trans_le hbs) hb
  have hCoreD : d ≤ layout.core := by rw [hCore]; omega
  have hPos : ∀ j, 0 < mdLayerSize t s b j := by
    intro j
    unfold mdLayerSize
    split
    · exact hb
    · exact hb.trans_le hbs
  obtain ⟨G, hMax, hDegrees⟩ :=
    mdLayer_graph layout plan (fun _ => rfl) hPos hCoreD (fun j hj => hHigh j.val hj)
  let V := mdLayerVertices layout
  let U := Finset.univ.biUnion V
  let E := Finset.univ \ U
  have hU : U.card = t*s+b := by
    change (Finset.univ.biUnion V).card = _
    rw [Finset.card_biUnion (mdLayerVertices_disjoint layout)]
    simp only [V, mdLayerVertices_card, mdLayerSize]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j = t then b else s), Finset.sum_range_succ]
    simp only [ite_true]
    have hInit : (∑ j ∈ Finset.range t, if j = t then b else s) = t*s := by
      calc
        _ = ∑ _j ∈ Finset.range t, s :=
          Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_range.mp hj).ne
        _ = _ := by simp
    rw [hInit]
  have hE : E.card = 2*d+ρ := by
    change ((Finset.univ : Finset (Fin n)) \ U).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hU]
    change n-(t*s+b) = 2*d+ρ
    rw [hn]
    omega
  have hMem (v : Fin n) (hv : v ∈ U) : ∃ j, v ∈ V j := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
    exact ⟨j, hj⟩
  let label (v : Fin n) := if hv : v ∈ U then (hMem v hv).choose.val else 0
  have hGood (v : Fin n) (hv : v ∉ E) :
      ∃ j : Fin (t+1), label v = j.val ∧ v ∈ V j := by
    have hu : v ∈ U := by simpa [E] using hv
    exact ⟨(hMem v hu).choose, by simp [label, hu], (hMem v hu).choose_spec⟩
  refine ⟨G, hMax, ?_⟩
  have hBound : mdSpread G k ≤ s+E.card := by
    apply mdSpread_le_of_fibres G E label d
    · intro v hv
      obtain ⟨j, hLabel, hV⟩ := hGood v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hV
      rw [hLabel, hDegrees]
    · intro j
      by_cases hj : j < t+1
      · let q : Fin (t+1) := ⟨j,hj⟩
        have hSub : (Finset.univ.filter (fun v => label v = j ∧ v ∉ E)) ⊆ V q := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          obtain ⟨i, hval, hi⟩ := hGood v hv'.2
          have hEq : i = q := Fin.ext (hval.symm.trans hv'.1)
          simpa [hEq] using hi
        apply (Finset.card_le_card hSub).trans
        change (mdLayerVertices layout q).card ≤ s
        rw [mdLayerVertices_card]
        unfold mdLayerSize
        split
        · exact hbs
        · exact le_rfl
      · have hEmpty : (Finset.univ.filter (fun v => label v = j ∧ v ∉ E)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          obtain ⟨i, hval, _⟩ := hGood v hv'.2
          exact hj (hv'.1 ▸ hval ▸ i.isLt)
        change (Finset.univ.filter (fun v => label v = j ∧ v ∉ E)).card ≤ s
        rw [hEmpty, Finset.card_empty]
        exact Nat.zero_le _
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro d k hd
  let h := k+1
  let r := (d+h-1)/h
  let t := (2*d+h-1)/h
  let T := ∑ j ∈ Finset.range t, j
  let D := t*d-h*T
  let φ := t*h-d
  let M := t*φ+D
  have hh : 0 < h := Nat.succ_pos _
  have hrData : 0 < r ∧ d ≤ r*h ∧ (r-1)*h < d := mdCeil_mul_bounds d h hd hh
  have htData : 0 < t ∧ 2*d ≤ t*h ∧ (t-1)*h < 2*d :=
    mdCeil_mul_bounds (2*d) h (by omega) hh
  obtain ⟨hr, hrd, hrPrev⟩ := hrData
  obtain ⟨ht, htd, htPrev⟩ := htData
  have hrt : r ≤ t := Nat.div_le_div_right (by omega)
  have hHigh (j : ℕ) (hj : r ≤ j) : d ≤ j*h := hrd.trans (Nat.mul_le_mul_right h hj)
  have hDData : 0 < D ∧ D ≤ d ∧ 2*D = t*(2*d-(t-1)*h) := mdTri_pos_le ht htd htPrev
  obtain ⟨hDpos, hDd, hDformula⟩ := hDData
  have hDsum : D+h*T = t*d := by
    have hle : h*T ≤ t*d := by
      by_contra! hlt
      exact (Nat.not_lt_zero D) (by simpa [D, Nat.sub_eq_zero_of_le hlt.le] using hDpos)
    exact Nat.sub_add_cancel hle
  have hφd : d ≤ φ := by change d ≤ t*h-d; omega
  have hM : 0 < M := by change 0 < t*φ+D; omega
  have hCoef : mdLeadingCoefficient d k = (φ:ℝ)/(M:ℝ) := by
    have htEq : (2*d+k)/(k+1) = t := by
      change (2*d+k)/(k+1) = (2*d+(k+1)-1)/(k+1)
      congr 1
    unfold mdLeadingCoefficient
    dsimp only
    rw [htEq, max_eq_right ht]
    change 2*((t:ℝ)*h-d)/((h:ℝ)*t*((t:ℝ)+1)) = (φ:ℝ)/(M:ℝ)
    have hφR : (φ:ℝ) = (t:ℝ)*h-d := by
      change ((t*h-d : ℕ):ℝ) = _
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
    have hDR : (D:ℝ)+(h:ℝ)*T = (t:ℝ)*d := by exact_mod_cast hDsum
    have hTR : (T:ℝ)*2 = (t:ℝ)*((t:ℝ)-1) := by
      have hT := Finset.sum_range_id_mul_two t
      change T*2 = t*(t-1) at hT
      have hCast : ((t-1:ℕ):ℝ) = (t:ℝ)-1 := by rw [Nat.cast_sub ht, Nat.cast_one]
      have hTR' : (T:ℝ)*2 = (t:ℝ)*((t-1:ℕ):ℝ) := by exact_mod_cast hT
      rwa [hCast] at hTR'
    have hMR : (M:ℝ) = (t:ℝ)*φ+D := by simp [M]
    have hDen : 2*(M:ℝ) = (h:ℝ)*t*((t:ℝ)+1) := by
      rw [hMR, hφR]
      nlinarith only [hDR, congrArg (fun x : ℝ => (h:ℝ)*x) hTR]
    rw [← hφR, ← hDen]
    have hNonzero : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  let C := 2*d+M
  have hBounds : ∀ᶠ n : ℕ in Filter.atTop,
      mdLeadingCoefficient d k ≤ (mdMinimumSpread n d k : ℝ)/n ∧
      (mdMinimumSpread n d k : ℝ)/n ≤ mdLeadingCoefficient d k+(C:ℝ)/n := by
    filter_upwards [Filter.eventually_ge_atTop C] with n hn
    let σ := (n-2*d)/M
    let ρ := (n-2*d)%M
    have hσ : 1 ≤ σ := (Nat.le_div_iff_mul_le hM).mpr (by
      rw [Nat.one_mul]
      change 2*d+M ≤ n at hn
      omega)
    have hρ : ρ < M := Nat.mod_lt _ hM
    have hnD : d < n := by change 2*d+M ≤ n at hn; omega
    have hnPos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hSplit : n = M*σ+2*d+ρ := by
      have hEq := Nat.mod_add_div (n-2*d) M
      change ρ+M*σ = n-2*d at hEq
      omega
    have hSize : n = t*(φ*σ)+D*σ+2*d+ρ := by
      conv_lhs => rw [hSplit]
      dsimp only [M]
      ring
    have hCap : d ≤ φ*σ := hφd.trans (by simpa using Nat.mul_le_mul_left φ hσ)
    have hCapLast : D ≤ D*σ := by simpa using Nat.mul_le_mul_left D hσ
    obtain ⟨plan⟩ := mdPlan_exists hr hrt hrPrev hHigh hDsum hDd rfl hCap hCapLast
    have hb : 0 < D*σ := Nat.mul_pos hDpos hσ
    have hbs : D*σ ≤ φ*σ := Nat.mul_le_mul_right σ (hDd.trans hφd)
    have hGraph : ∃ G : SimpleGraph (Fin n), mdMaximalDegenerate G d ∧
        mdSpread G k ≤ φ*σ+2*d+ρ := by
      rw [hSize]
      exact mdSpread_of_plan (k := k) hrt hb hbs plan hHigh
    obtain ⟨G, hG, hSpread⟩ := hGraph
    let S : Set ℕ := {s | ∃ H : SimpleGraph (Fin n), mdMaximalDegenerate H d ∧ mdSpread H k = s}
    have hMem : mdSpread G k ∈ S := ⟨G,hG,rfl⟩
    have hMin : mdMinimumSpread n d k ∈ S := Nat.sInf_mem ⟨_,hMem⟩
    obtain ⟨H,hH,hEq⟩ := hMin
    have hSmall : mdMinimumSpread n d k ≤ φ*σ+2*d+ρ :=
      (Nat.sInf_le hMem).trans hSpread
    constructor
    · have hFloor := mdSpread_double_lower (k := k) hnD hH t
      rw [hEq] at hFloor
      have hDenPos : (0:ℝ) < (h:ℝ)*t*((t:ℝ)+1) := by
        have hhR : (0:ℝ) < h := by exact_mod_cast hh
        have htR : (0:ℝ) < t := by exact_mod_cast ht
        positivity
      have hCoeffDef : mdLeadingCoefficient d k =
          2*((t:ℝ)*h-d)/((h:ℝ)*t*((t:ℝ)+1)) := by
        have he : (2*d+k)/(k+1) = t := by
          change (2*d+k)/(k+1) = (2*d+(k+1)-1)/(k+1)
          congr 1
        unfold mdLeadingCoefficient
        dsimp only
        rw [he, max_eq_right ht]
      rw [hCoeffDef]
      apply (le_div_iff₀ hnPos).mpr
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hDenPos).mpr
      simpa [h, mul_comm] using hFloor
    · have hMReal : (0:ℝ) < M := by exact_mod_cast hM
      have hσReal : (σ:ℝ) ≤ (n:ℝ)/M := by
        apply (le_div_iff₀ hMReal).mpr
        have hle : σ*M ≤ n := by rw [Nat.mul_comm, hSplit]; omega
        exact_mod_cast hle
      have hMul := mul_le_mul_of_nonneg_left hσReal (show (0:ℝ) ≤ φ by positivity)
      have hSmallR : (mdMinimumSpread n d k : ℝ) ≤ (φ:ℝ)*σ+(2*d+ρ : ℕ) := by
        exact_mod_cast (show mdMinimumSpread n d k ≤ φ*σ+(2*d+ρ) by simpa only [Nat.add_assoc] using hSmall)
      have hError : ((2*d+ρ : ℕ):ℝ) ≤ (C:ℝ) := by
        exact_mod_cast (show 2*d+ρ ≤ C from Nat.add_le_add_left hρ.le _)
      have hUpper : (mdMinimumSpread n d k : ℝ) ≤ ((φ:ℝ)/M)*n+C := by
        rw [← mul_div_assoc, mul_comm (φ:ℝ) (n:ℝ), mul_div_assoc, mul_comm (n:ℝ)] at hMul
        linarith only [hMul,hSmallR,hError]
      rw [hCoef]
      apply (div_le_iff₀ hnPos).mpr
      have hCancel : (C:ℝ)/n*n = C := div_mul_cancel₀ _ hnPos.ne'
      rw [add_mul,hCancel]
      exact hUpper
  have hLower : Filter.Tendsto (fun _ : ℕ => mdLeadingCoefficient d k)
      Filter.atTop (nhds (mdLeadingCoefficient d k)) := tendsto_const_nhds
  have hUpper : Filter.Tendsto (fun n : ℕ => mdLeadingCoefficient d k+(C:ℝ)/n)
      Filter.atTop (nhds (mdLeadingCoefficient d k)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)).const_add (mdLeadingCoefficient d k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
    (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2))
