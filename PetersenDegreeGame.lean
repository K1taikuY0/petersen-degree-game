import Std

/-!
# The 1-degree Maker–Breaker game on the Petersen graph

Maker moves first. The horizon counts Maker moves, and a star is completed
as soon as Maker owns all of its edges.
-/

namespace PetersenDegreeGame

abbrev Vertex := Fin 10
abbrev Edge := Fin 15
abbrev Claims := List Edge

def vertexLabels : Vector (Nat × Nat) 10 :=
  #v[(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
     (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def edgeEnds : Vector (Vertex × Vertex) 15 :=
  #v[(0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6),
     (2, 8), (3, 4), (3, 5), (3, 7), (4, 9), (5, 8), (6, 7)]

def vertices : List Vertex := List.finRange 10
def edges : List Edge := List.finRange 15

@[simp] theorem mem_edges (e : Edge) : e ∈ edges :=
  List.mem_ofFn.mpr ⟨e, rfl⟩

def disjoint (x y : Nat × Nat) : Prop :=
  x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2

theorem vertex_labels_correct :
    (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
      decide (a < b) == vertexLabels.toList.contains (a.val, b.val))) = true ∧
    vertexLabels.toList.Nodup ∧
    vertexLabels.toList.all (fun x => decide (x.1 < x.2 ∧ x.2 < 5)) = true := by
  decide

instance (x y : Nat × Nat) : Decidable (disjoint x y) := by
  unfold disjoint
  infer_instance

theorem edge_labels_correct :
    edgeEnds.toList.Nodup ∧
    edgeEnds.toList.all (fun (x, y) => decide (x < y)) = true ∧
    (vertices.all fun x => vertices.all fun y =>
      decide (x < y ∧ disjoint (vertexLabels.get x) (vertexLabels.get y)) ==
        edgeEnds.toList.contains (x, y)) = true := by
  decide

def stars : List (List Edge) :=
  [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [6, 9, 12],
   [3, 10, 13], [4, 7, 14], [0, 11, 14], [1, 8, 13], [2, 5, 12]]

theorem stars_correct :
    stars = vertices.map (fun v => edges.filter fun e =>
      let (x, y) := edgeEnds.get e
      x == v || y == v) := by
  decide

def Closed (m : Claims) : Prop :=
  ∃ star ∈ stars, ∀ e ∈ star, e ∈ m

def Free (m b : Claims) (e : Edge) : Prop :=
  e ∉ m ∧ e ∉ b

/-- Maker already owns a star or can force one within the given horizon. -/
def CanForce : Nat → Claims → Claims → Prop
  | 0, m, _ => Closed m
  | n + 1, m, b =>
    Closed m ∨ ∃ e : Edge, Free m b e ∧
      (Closed (e :: m) ∨
        (∃ r : Edge, Free (e :: m) b r) ∧
        ∀ r : Edge, Free (e :: m) b r → CanForce n (e :: m) (r :: b))

/-- Breaker can keep every star incomplete through the given Maker horizon. -/
def CanHold : Nat → Claims → Claims → Prop
  | 0, m, _ => ¬ Closed m
  | n + 1, m, b =>
    ¬ Closed m ∧ ∀ e : Edge, Free m b e →
      ¬ Closed (e :: m) ∧
      ((¬ ∃ r : Edge, Free (e :: m) b r) ∨
        ∃ r : Edge, Free (e :: m) b r ∧ CanHold n (e :: m) (r :: b))

theorem hold_iff_not_force (n : Nat) (m b : Claims) :
    CanHold n m b ↔ ¬ CanForce n m b := by
  classical
  induction n generalizing m b with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨incomplete, hold⟩ (done | ⟨e, he, done | ⟨reply, next⟩⟩)
      · exact incomplete done
      · exact (hold e he).1 done
      · rcases (hold e he).2 with exhausted | ⟨r, hr, holds⟩
        · exact exhausted reply
        · exact (ih (e :: m) (r :: b)).mp holds (next r hr)
    · intro noWin
      refine ⟨fun done => noWin (Or.inl done), ?_⟩
      intro e he
      refine ⟨fun done => noWin (Or.inr ⟨e, he, Or.inl done⟩), ?_⟩
      by_cases reply : ∃ r : Edge, Free (e :: m) b r
      · apply Or.inr
        apply Classical.byContradiction
        intro noHold
        apply noWin
        refine Or.inr ⟨e, he, Or.inr ⟨reply, ?_⟩⟩
        intro r hr
        exact Classical.byContradiction fun lose =>
          noHold ⟨r, hr, (ih (e :: m) (r :: b)).mpr lose⟩
      · exact Or.inl reply

def closed (m : Claims) : Bool :=
  stars.any fun star => star.all m.contains

def free (m b : Claims) (e : Edge) : Bool :=
  !m.contains e && !b.contains e

def legal (m b : Claims) : List Edge :=
  edges.filter (free m b)

theorem closed_correct (m : Claims) : closed m = true ↔ Closed m := by
  simp [closed, Closed, List.any_eq_true, List.all_eq_true]

theorem free_correct (m b : Claims) (e : Edge) : free m b e = true ↔ Free m b e := by
  simp [free, Free]

theorem legal_correct (m b : Claims) (e : Edge) :
    e ∈ legal m b ↔ Free m b e := by
  simp [legal, free_correct]

def missing (star : List Edge) (m : Claims) : List Edge :=
  star.filter fun e => !m.contains e

theorem mem_missing (star : List Edge) (m : Claims) (e : Edge) :
    e ∈ missing star m ↔ e ∈ star ∧ e ∉ m := by
  simp [missing]

theorem missing_step (star : List Edge) (m : Claims) (e : Edge)
    (hs : star.Nodup) :
    (missing star m).length ≤ (missing star (e :: m)).length + 1 := by
  induction star with
  | nil => simp [missing]
  | cons a rest ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hs
    by_cases h : a = e
    · subst a
      have same : missing rest (e :: m) = missing rest m := by
        apply List.filter_congr
        intro x hx
        have hxe : x ≠ e := by
          intro eq
          subst x
          exact ha hx
        simp [hxe]
      have tail : missing (e :: rest) (e :: m) = missing rest (e :: m) := by
        simp [missing]
      rw [tail, same]
      by_cases he : e ∈ m
      · have skip : missing (e :: rest) m = missing rest m := by simp [missing, he]
        rw [skip]
        omega
      · have keep : missing (e :: rest) m = e :: missing rest m := by
          simp [missing, he]
        simp [keep, Nat.succ_eq_add_one]
    · by_cases hm : a ∈ m
      · simpa [missing, hm, h] using ih hn
      · have rec := ih hn
        simp [missing, hm, h] at *
        omega

def Possible (n : Nat) (m b : Claims) : Prop :=
  ∃ star ∈ stars, (missing star m).length ≤ n ∧
    ∀ e ∈ missing star m, e ∉ b

def possible (n : Nat) (m b : Claims) : Bool :=
  stars.any fun star =>
    let todo := missing star m
    decide (todo.length ≤ n) && todo.all fun e => !b.contains e

theorem possible_correct (n : Nat) (m b : Claims) :
    possible n m b = true ↔ Possible n m b := by
  simp [Possible, possible, List.any_eq_true, List.all_eq_true]

theorem star_nodup : stars.all (fun star => decide star.Nodup) = true := by decide

theorem closed_possible (n : Nat) (m b : Claims) (h : Closed m) :
    Possible n m b := by
  obtain ⟨star, hstar, hall⟩ := h
  have empty : missing star m = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have h := (mem_missing star m e).mp he
    exact h.2 (hall e h.1)
  exact ⟨star, hstar, by simp [empty]⟩

theorem possible_before (n : Nat) (m b : Claims) (e : Edge)
    (he : Free m b e) (h : Possible n (e :: m) b) : Possible (n + 1) m b := by
  obtain ⟨star, hstar, hlen, hblocks⟩ := h
  have distinct : star.Nodup := by
    have h := star_nodup
    simpa using (List.all_eq_true.mp h) star hstar
  refine ⟨star, hstar, by have := missing_step star m e distinct; omega, ?_⟩
  intro f hf
  by_cases same : f = e
  · exact same ▸ he.2
  · apply hblocks f
    have h := (mem_missing star m f).mp hf
    exact (mem_missing star (e :: m) f).mpr ⟨h.1, by simp [same, h.2]⟩

theorem force_possible (n : Nat) (m b : Claims) (h : CanForce n m b) :
    Possible n m b := by
  induction n generalizing m b with
  | zero => exact closed_possible 0 m b h
  | succ n ih =>
    rcases h with already | ⟨e, he, done | ⟨⟨r, hr⟩, next⟩⟩
    · exact closed_possible (n + 1) m b already
    · exact possible_before n m b e he (closed_possible n (e :: m) b done)
    · apply possible_before n m b e he
      obtain ⟨star, hstar, hlen, hblocks⟩ := ih (e :: m) (r :: b) (next r hr)
      exact ⟨star, hstar, hlen, fun f hf hb => hblocks f hf (List.mem_cons_of_mem _ hb)⟩

/-- Exhaustive search with a success test before the next Breaker move. -/
def search : Nat → Claims → Claims → Bool
  | 0, m, _ => closed m
  | 1, m, b => possible 1 m b &&
    (closed m || (legal m b).any fun e => closed (e :: m))
  | n + 2, m, b => possible (n + 2) m b &&
    (closed m || (legal m b).any fun e =>
      let m' := e :: m
      let replies := legal m' b
      closed m' || (!replies.isEmpty && replies.all fun r => search (n + 1) m' (r :: b)))

theorem one_turn (m b : Claims) :
    CanForce 1 m b ↔ Closed m ∨ ∃ e, Free m b e ∧ Closed (e :: m) := by
  constructor
  · rintro (already | ⟨e, he, done | ⟨⟨r, hr⟩, reply⟩⟩)
    · exact Or.inl already
    · exact Or.inr ⟨e, he, done⟩
    · exact Or.inr ⟨e, he, reply r hr⟩
  · rintro (already | ⟨e, he, done⟩)
    · exact Or.inl already
    · exact Or.inr ⟨e, he, Or.inl done⟩

theorem search_correct (n : Nat) (m b : Claims) :
    search n m b = true ↔ CanForce n m b := by
  induction n generalizing m b with
  | zero => exact closed_correct m
  | succ n ih =>
    have expand : search (n + 1) m b = true ↔ Possible (n + 1) m b ∧ CanForce (n + 1) m b := by
      cases n with
      | zero =>
        simp [search, one_turn, possible_correct, closed_correct, List.any_eq_true, legal_correct]
      | succ n =>
        have replyExists (xs : List Edge) : (!xs.isEmpty) = true ↔ ∃ e ∈ xs, True := by
          cases xs <;> simp
        simp [search, CanForce, closed_correct, List.any_eq_true, List.all_eq_true,
          ih, legal_correct, possible_correct, replyExists]
    exact expand.trans ⟨And.right, fun h => ⟨force_possible (n + 1) m b h, h⟩⟩

def adjacent (e f : Edge) : Bool :=
  let (a, b) := edgeEnds.get e
  let (c, d) := edgeEnds.get f
  a == c || a == d || b == c || b == d

def openingHorizon (e f : Edge) : Nat :=
  if adjacent e f then 5 else 4

/-- Every star has an image star. Subset inclusion suffices for transporting a win. -/
def MapsStars (p : Edge → Edge) : Prop :=
  ∀ star ∈ stars, ∃ target ∈ stars, ∀ e ∈ target, e ∈ star.map p

theorem closed_map {p : Edge → Edge} (hp : MapsStars p) {m : Claims} :
    Closed m → Closed (m.map p) := by
  rintro ⟨star, hstar, owned⟩
  obtain ⟨target, htarget, covers⟩ := hp star hstar
  refine ⟨target, htarget, ?_⟩
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (covers e he)
  exact List.mem_map_of_mem (owned f hf)

theorem free_map {p q : Edge → Edge} (left : ∀ e, q (p e) = e)
    {m b : Claims} {e : Edge} :
    Free (m.map p) (b.map p) (p e) ↔ Free m b e := by
  have mem (xs : Claims) : p e ∈ xs.map p ↔ e ∈ xs := by
    constructor
    · intro h
      obtain ⟨f, hf, eq⟩ := List.mem_map.mp h
      have same : f = e := by simpa only [left] using congrArg q eq
      simpa only [same] using hf
    · exact List.mem_map_of_mem
  simp only [Free, mem]

theorem force_map {p q : Edge → Edge}
    (left : ∀ e, q (p e) = e) (right : ∀ e, p (q e) = e)
    (hp : MapsStars p) (n : Nat) (m b : Claims) :
    CanForce n m b → CanForce n (m.map p) (b.map p) := by
  induction n generalizing m b with
  | zero => exact closed_map hp
  | succ n ih =>
    rintro (already | ⟨e, he, done | ⟨⟨r, hr⟩, next⟩⟩)
    · exact Or.inl (closed_map hp already)
    · exact Or.inr ⟨p e, (free_map left).mpr he, Or.inl (closed_map hp done)⟩
    · refine Or.inr ⟨p e, (free_map left).mpr he, Or.inr ⟨?_, ?_⟩⟩
      · exact ⟨p r, (free_map left).mpr hr⟩
      · intro f hf
        have before : Free (e :: m) b (q f) := (free_map left).mp (by
          simpa only [right, List.map_cons] using hf)
        simpa only [List.map_cons, right] using ih (e :: m) (q f :: b) (next (q f) before)

private def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

private def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap (insertEverywhere x)

private def edgeImage (labels : List Nat) (e : Edge) : Edge :=
  let mapVertex (v : Vertex) : Vertex :=
    let (a, b) := vertexLabels.get v
    let (x, y) := (labels[a]!, labels[b]!)
    Fin.ofNat' 10 (vertexLabels.toList.idxOf (min x y, max x y))
  let (a, b) := edgeEnds.get e
  let (x, y) := (mapVertex a, mapVertex b)
  let endpoints := if x < y then (x, y) else (y, x)
  Fin.ofNat' 15 (edgeEnds.toList.idxOf endpoints)

private structure Relabeling where
  images : Vector Edge 15
  preimages : Vector Edge 15

private def Relabeling.forward (p : Relabeling) : Edge → Edge := p.images.get
private def Relabeling.backward (p : Relabeling) : Edge → Edge := p.preimages.get

private def relabelings : List Relabeling :=
  (permutations [0, 1, 2, 3, 4]).map fun labels =>
    let images := Vector.ofFn (edgeImage labels)
    ⟨images, Vector.ofFn fun e => Fin.ofNat' 15 (images.toList.idxOf e)⟩

private def mapsStars (p : Edge → Edge) : Bool :=
  stars.all fun star => stars.any fun target => target.all (star.map p).contains

private theorem mapsStars_correct (p : Edge → Edge) :
    mapsStars p = true ↔ MapsStars p := by
  simp [mapsStars, MapsStars, List.all_eq_true, List.any_eq_true]

private def validRelabeling (p : Relabeling) : Bool :=
  (edges.all fun e => p.backward (p.forward e) == e) &&
  (edges.all fun e => p.forward (p.backward e) == e) &&
  mapsStars p.forward && mapsStars p.backward

private theorem relabelings_valid : relabelings.all validRelabeling = true := by
  native_decide

private theorem relabel_force_iff (p : Relabeling) (hp : p ∈ relabelings)
    (n : Nat) (m b : Claims) :
    CanForce n (m.map p.forward) (b.map p.forward) ↔ CanForce n m b := by
  have valid := List.all_eq_true.mp relabelings_valid p hp
  simp only [validRelabeling, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    mem_edges, true_implies, mapsStars_correct] at valid
  obtain ⟨⟨⟨left, right⟩, forward⟩, backward⟩ := valid
  refine ⟨fun h => ?_, force_map left right forward n m b⟩
  simpa only [List.map_map, Function.comp_def, left, List.map_id'] using
    force_map right left backward n (m.map p.forward) (b.map p.forward) h

private def representatives : List Edge := [1, 3, 4]

private def matchesOpening (e f r : Edge) (p : Relabeling) : Bool :=
  (p.forward 0 == e) && (p.forward r == f) &&
  (openingHorizon 0 r == openingHorizon e f)

private theorem representatives_cover :
    (edges.all fun e => (edges.filter (· != e)).all fun f =>
      representatives.any fun r => relabelings.any (matchesOpening e f r)) = true := by
  native_decide

private theorem representative_values :
    (representatives.all fun r =>
      search (openingHorizon 0 r) [0] [r] &&
      !search (openingHorizon 0 r - 1) [0] [r]) = true := by
  native_decide

theorem opening_horizon_exact (e f : Edge) (hne : f ≠ e) :
    CanForce (openingHorizon e f) [e] [f] ∧
    ¬ CanForce (openingHorizon e f - 1) [e] [f] := by
  have hcover := List.all_eq_true.mp representatives_cover e (mem_edges e)
  have hf : f ∈ edges.filter (· != e) := by simp [hne]
  have h := List.all_eq_true.mp hcover f hf
  simp only [List.any_eq_true, matchesOpening, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r, hr, p, hp, ⟨hm, hb⟩, horizon⟩ := h
  have values := List.all_eq_true.mp representative_values r hr
  simp only [Bool.and_eq_true, Bool.not_eq_true', search_correct] at values
  obtain ⟨win, loss⟩ := values
  have positive := (relabel_force_iff p hp (openingHorizon 0 r) [0] [r]).mpr win
  have negative : ¬ CanForce (openingHorizon 0 r - 1) [0] [r] := by
    rw [← search_correct, loss]
    decide
  have negative := mt (relabel_force_iff p hp (openingHorizon 0 r - 1) [0] [r]).mp negative
  simpa only [List.map_cons, List.map_nil, hm, hb, horizon] using And.intro positive negative

private theorem extend_horizon (n : Nat) (m b : Claims) :
    CanForce n m b → CanForce (n + 1) m b := by
  induction n generalizing m b with
  | zero => exact Or.inl
  | succ n ih =>
    rintro (already | ⟨e, he, done | ⟨reply, next⟩⟩)
    · exact Or.inl already
    · exact Or.inr ⟨e, he, Or.inl done⟩
    · exact Or.inr ⟨e, he, Or.inr ⟨reply, fun r hr => ih _ _ (next r hr)⟩⟩

theorem maker_wins_in_six : CanForce 6 [] [] := by
  refine Or.inr ⟨0, by simp [Free], Or.inr ⟨⟨1, by simp [Free]⟩, ?_⟩⟩
  intro f hf
  have hne : f ≠ 0 := by simpa [Free] using hf
  have win := (opening_horizon_exact 0 f hne).1
  unfold openingHorizon at win
  split at win
  · exact win
  · exact extend_horizon 4 [0] [f] win

private theorem adjacent_replies :
    (edges.all fun e => edges.any fun f => f != e && adjacent e f) = true := by
  decide

private theorem no_single_star : (edges.all fun e => !closed [e]) = true := by
  decide

theorem maker_cannot_force_five : ¬ CanForce 5 [] [] := by
  rintro (done | ⟨e, _, done | ⟨_, next⟩⟩)
  · have impossible : ¬ Closed [] := by
      rw [← closed_correct]
      decide
    exact impossible done
  · have single := List.all_eq_true.mp no_single_star e (mem_edges e)
    simp [(closed_correct [e]).mpr done] at single
  · have reply := List.all_eq_true.mp adjacent_replies e (mem_edges e)
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at reply
    obtain ⟨f, _, hne, hadj⟩ := reply
    have loss := (opening_horizon_exact e f hne).2
    simp only [openingHorizon, hadj, if_true] at loss
    exact loss (next f (by simp [Free, hne]))

theorem optimal_maker_horizon : CanForce 6 [] [] ∧ ¬ CanForce 5 [] [] :=
  ⟨maker_wins_in_six, maker_cannot_force_five⟩

theorem breaker_can_hold_five : CanHold 5 [] [] :=
  (hold_iff_not_force 5 [] []).mpr maker_cannot_force_five

#print axioms maker_wins_in_six
#print axioms breaker_can_hold_five
#print axioms opening_horizon_exact

end PetersenDegreeGame
