import PrimeColoring

namespace RookVisibility

abbrev Square (n : Nat) := Fin n × Fin n
abbrev Vertex (n : Nat) := Bool × Square n

def rookAdj {n : Nat} (x y : Square n) : Prop :=
  x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)

def edgeAdj (x y : Bool) : Prop := x ≠ y

def productAdj {n : Nat} (x y : Vertex n) : Prop :=
  (x.1 = y.1 ∧ rookAdj x.2 y.2) ∨ (edgeAdj x.1 y.1 ∧ x.2 = y.2)

/-- A same-color pair is adjacent or has a two-edge path with a
different-colored interior vertex. A nonadjacent pair then has distance two. -/
def ValidColoring {V C : Type} (adj : V → V → Prop) (c : V → C) : Prop :=
  ∀ x y, x ≠ y → c x = c y →
    adj x y ∨ ∃ z, adj x z ∧ adj z y ∧ c z ≠ c x

def HasColoring {V : Type} (adj : V → V → Prop) (k : Nat) : Prop :=
  ∃ c : V → Fin k, ValidColoring adj c

private theorem residue_bounds {p n : Nat} (hp : 0 < p) (u v : Fin n) :
    0 ≤ residue p u v ∧ residue p u v < p := by
  unfold residue
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

def palette {p n : Nat} (hp : 0 < p) (x : Vertex n) : Fin (2 * p) :=
  let shade := (residue p x.2.1 x.2.2).toNat
  let offset := if x.1 then p else 0
  ⟨offset + shade, by
    have bounds := residue_bounds hp x.2.1 x.2.2
    dsimp [offset, shade]
    split <;> omega⟩

private theorem same_color {p n : Nat} {hp : 0 < p} {a b : Bool} {i j k l : Fin n}
    (h : palette hp (a, i, j) = palette hp (b, k, l)) :
    a = b ∧ residue p i j = residue p k l := by
  have equality := congrArg Fin.val h
  have first := residue_bounds hp i j
  have second := residue_bounds hp k l
  cases a <;> cases b <;> simp [palette] at equality ⊢ <;> omega

theorem product_coloring {p n : Nat} (prime : IsPrime p) (hn : n ≤ p * p) :
    HasColoring (@productAdj n) (2 * p) := by
  have hp : 0 < p := by have := prime.1; omega
  refine ⟨palette hp, ?_⟩
  rintro ⟨a, i, j⟩ ⟨b, k, l⟩ distinct same
  obtain ⟨layer, shade⟩ := same_color same
  subst b
  by_cases row : i = k
  · exact Or.inl (Or.inl ⟨rfl, fun h => distinct (congrArg (a, ·) h), Or.inl row⟩)
  by_cases col : j = l
  · exact Or.inl (Or.inl ⟨rfl, fun h => distinct (congrArg (a, ·) h), Or.inr col⟩)
  rcases rectangle_free prime hn i k j l row col shade with h | h
  · refine Or.inr ⟨(a, i, l), Or.inl ⟨rfl, ?_, Or.inl rfl⟩,
        Or.inl ⟨rfl, ?_, Or.inr rfl⟩, fun e => h (same_color e).2⟩
    · intro e
      exact col (congrArg Prod.snd e)
    · intro e
      exact row (congrArg Prod.fst e)
  · refine Or.inr ⟨(a, k, j), Or.inl ⟨rfl, ?_, Or.inr rfl⟩,
        Or.inl ⟨rfl, ?_, Or.inl rfl⟩, fun e => h (same_color e).2⟩
    · intro e
      exact row (congrArg Prod.fst e)
    · intro e
      exact col (congrArg Prod.snd e)

private theorem nodup_subset_length {α : Type} [DecidableEq α] {xs ys : List α}
    (distinct : xs.Nodup) (subset : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a tail ih =>
    have parts := List.nodup_cons.mp distinct
    have ha : a ∈ ys := subset a (by simp)
    have sub : ∀ x ∈ tail, x ∈ ys.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => parts.1 (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (subset x (by simp [hx]))
    have hlen := ih parts.2 sub
    rw [List.length_erase_of_mem ha] at hlen
    have positive : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem index_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

private theorem fin_range_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro membership
      obtain ⟨i, _, hi⟩ := List.mem_map.mp membership
      have impossible := congrArg Fin.val hi
      simp at impossible
    · simpa [List.Nodup, List.pairwise_map] using ih

private theorem coordinate_missing {n : Nat} (xs : List (Fin n)) (h : xs.length < n) :
    ∃ x : Fin n, x ∉ xs := by
  apply Classical.byContradiction
  intro existsMissing
  have notMissing (x : Fin n) : x ∈ xs :=
    Classical.byContradiction fun absent => existsMissing ⟨x, absent⟩
  have seen := nodup_subset_length (fin_range_nodup n) (fun x _ => notMissing x)
  simp at seen
  omega

def Dominates {n : Nat} (cells : List (Square n)) : Prop :=
  ∀ v, ∃ d ∈ cells, d = v ∨ rookAdj d v

def ExactDomination (n bound : Nat) : Prop :=
  (∀ cells : List (Square n), Dominates cells → bound ≤ cells.length) ∧
  ∃ cells : List (Square n), Dominates cells ∧ cells.length = bound

theorem domination_lower {n : Nat} {cells : List (Square n)} (h : Dominates cells) :
    n ≤ cells.length := by
  apply Classical.byContradiction
  intro notEnough
  have small : cells.length < n := by omega
  obtain ⟨i, hi⟩ := coordinate_missing (cells.map Prod.fst) (by simpa using small)
  obtain ⟨j, hj⟩ := coordinate_missing (cells.map Prod.snd) (by simpa using small)
  obtain ⟨v, hv, same | ⟨_, row | col⟩⟩ := h (i, j)
  · subst v
    exact hi (List.mem_map_of_mem hv)
  · have present : v.1 ∈ cells.map Prod.fst := List.mem_map_of_mem hv
    change v.1 = i at row
    rw [row] at present
    exact hi present
  · have present : v.2 ∈ cells.map Prod.snd := List.mem_map_of_mem hv
    change v.2 = j at col
    rw [col] at present
    exact hj present

def diagonal (n : Nat) : List (Square n) := (List.finRange n).map fun i => (i, i)

theorem diagonal_dominates (n : Nat) : Dominates (diagonal n) ∧ (diagonal n).length = n := by
  refine ⟨?_, by simp [diagonal]⟩
  rintro ⟨i, j⟩
  refine ⟨(i, i), List.mem_map_of_mem (index_mem i), ?_⟩
  by_cases same : (i, i) = (i, j)
  · exact Or.inl same
  · exact Or.inr ⟨same, Or.inl rfl⟩

theorem rook_domination (n : Nat) : ExactDomination n n :=
  ⟨fun _ => domination_lower, ⟨diagonal n, diagonal_dominates n⟩⟩

theorem connected_rook {n : Nat} (x y : Square n) :
    x = y ∨ rookAdj x y ∨ ∃ z, rookAdj x z ∧ rookAdj z y := by
  rcases x with ⟨i, j⟩
  rcases y with ⟨k, l⟩
  by_cases same : (i, j) = (k, l)
  · exact Or.inl same
  by_cases row : i = k
  · exact Or.inr (Or.inl ⟨same, Or.inl row⟩)
  by_cases col : j = l
  · exact Or.inr (Or.inl ⟨same, Or.inr col⟩)
  exact Or.inr (Or.inr ⟨(i, l), ⟨fun e => col (congrArg Prod.snd e), Or.inl rfl⟩,
    ⟨fun e => row (congrArg Prod.fst e), Or.inr rfl⟩⟩)

theorem edge_graph_one_color : HasColoring edgeAdj 1 :=
  ⟨fun _ => 0, fun _ _ distinct _ => Or.inl distinct⟩

private theorem prime_three : IsPrime 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
  have hne0 : d ≠ 0 := by intro h; simp [h] at hd
  have hne2 : d ≠ 2 := by
    intro h
    subst d
    exact (by decide : ¬ 2 ∣ 3) hd
  omega

theorem counterexample_98 :
    HasColoring edgeAdj 1 ∧ HasColoring (@productAdj 7) 6 ∧ ExactDomination 7 7 :=
  ⟨edge_graph_one_color, product_coloring prime_three (by decide), rook_domination 7⟩

theorem prime_family {p : Nat} (prime : IsPrime p) (hp : 3 ≤ p) :
    HasColoring (@productAdj (p * p)) (2 * p) ∧
    ExactDomination (p * p) (p * p) ∧ 2 * p < p * p :=
  ⟨product_coloring prime (Nat.le_refl _), rook_domination _,
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩

theorem unbounded_gap (target : Nat) :
    ∃ p : Nat, IsPrime p ∧ HasColoring (@productAdj (p * p)) (2 * p) ∧
      ExactDomination (p * p) (p * p) ∧ target < p * p - 2 * p := by
  obtain ⟨p, large, prime⟩ := exists_large_prime (target + 2)
  have three : 3 ≤ p := by omega
  obtain ⟨coloring, domination, _⟩ := prime_family prime three
  have capacity := Nat.mul_le_mul_right p three
  exact ⟨p, prime, coloring, domination, by omega⟩

#print axioms counterexample_98
#print axioms prime_family
#print axioms unbounded_gap

end RookVisibility
