import Std.Data.HashSet
import Mathlib
import Lean.LibrarySuggestions.Default

#eval SimpleGraph

namespace Graphs

abbrev Vertex := Fin

structure Edge n where
  smaller : Vertex n
  larger : Vertex n
  isOrdered : smaller < larger

def makeEdge (u : Vertex n) (v : Vertex n) (distinct : u ≠ v) : Edge n :=
  match Nat.decLt u v with
  | isTrue uLtv => { smaller := u, larger := v, isOrdered := uLtv }
  | isFalse uGev => { smaller := v, larger := u, isOrdered := by grind }

lemma makeEdge_symm (u v : Vertex n) :
    (distinct : u ≠ v) -> makeEdge u v distinct = makeEdge v u (show v ≠ u by grind) := by
  intro
  unfold makeEdge
  cases Nat.decLt u v with
  | isTrue uLtv =>
    rw [show Nat.decLt v u = isFalse (by grind) by grind]
  | isFalse _ =>
    rw [show Nat.decLt v u = isTrue (by grind) by grind]

structure Graph n where
  edges : Edge n -> Bool

def empty n : Graph n := { edges := fun _ => false }

def complete n : Graph n := { edges := fun _ => true }

structure HasEdgeBetween (graph : Graph n) (u v : Vertex n) : Prop where
  distinct : u ≠ v
  hasEdge : graph.edges (makeEdge u v distinct) = true

theorem edge_symm : Symmetric (HasEdgeBetween graph) := by
  intro u v uvEdge
  constructor
  case distinct =>
    simp [eq_comm, uvEdge.distinct]
  case hasEdge =>
    rw [makeEdge_symm]
    exact uvEdge.hasEdge

structure Walk (graph : Graph n) where
  vertices : List (Vertex n)
  isNonempty : vertices ≠ []
  hasAdjacentVertices: List.IsChain (HasEdgeBetween graph) vertices

def Walk.startPoint {graph : Graph n} (walk : Walk graph) : Vertex n :=
  walk.vertices.head walk.isNonempty

def Walk.endPoint {graph : Graph n} (walk : Walk graph) : Vertex n :=
  walk.vertices.getLast walk.isNonempty

structure Path (graph : Graph n) where
  walk : Walk graph
  isNonRepeating : List.Nodup walk.vertices

def Path.length (path : Path graph) : Nat := path.walk.vertices.length

def Path.Contains {graph : Graph n} (p : Path graph) (v : Vertex n) : Prop :=
  v ∈ p.walk.vertices

instance {graph : Graph n} : Membership (Vertex n) (Path graph) := ⟨Path.Contains⟩

lemma path_contains_start_point : (path : Path graph) -> path.walk.startPoint ∈ path := by
  intro path
  simp only [Walk.startPoint, Membership.mem]
  unfold Path.Contains
  simp [List.head_eq_getElem]

lemma path_contains_end_point : (path : Path graph) -> path.walk.endPoint ∈ path := by
  intro path
  simp only [Walk.endPoint, Membership.mem]
  unfold Path.Contains
  simp [List.getLast_eq_getElem]

def Path.EndsIn {graph : Graph n} (path : Path graph) (v : Vertex n) : Prop :=
  path.walk.startPoint = v ∨ path.walk.endPoint = v

lemma path_contains_if_ends_in : (path : Path graph) -> (hendsIn : path.EndsIn v) -> v ∈ path := by
  intro path hEndsIn
  rcases hEndsIn with hstartPoint | hendPoint
  · have : path.walk.startPoint ∈ path := path_contains_start_point path
    rwa [hstartPoint] at this
  · have : path.walk.endPoint ∈ path := path_contains_end_point path
    rwa [hendPoint] at this

def Path.IsPathBetween {graph : Graph n} (path : Path graph) (u v : Vertex n) : Prop :=
    (path.walk.startPoint = u ∧ path.walk.endPoint = v)
  ∨ (path.walk.startPoint = v ∧ path.walk.endPoint = u)

-- TODO: this is wrong, i think i need hdiff: endPoint ≠ startPoint instead
lemma is_path_between_iff_ends_in_both_endpoints
  {graph : Graph n} (path : Path graph) (u v : Vertex n) (hdiff : u ≠ v) :
    path.IsPathBetween u v ↔ path.EndsIn u ∧ path.EndsIn v := by
  constructor
  · intro h
    cases h with
    | inl huv =>
      constructor
      · left
        exact huv.left
      · right
        exact huv.right
    | inr hvu =>
      constructor
      · right
        exact hvu.right
      · left
        exact hvu.left
  · intro ⟨hu, hv⟩
    unfold Path.EndsIn at hu hv
    constructor
    sorry

structure PathBetween (graph : Graph n) (u v : Vertex n) extends path : Path graph where
  between : path.IsPathBetween u v

theorem path_between_symm (graph : Graph n) (path : Path graph) :
    Symmetric (path.IsPathBetween) := by
  intro u v betweenuv
  cases betweenuv with
  | inl huv =>
    right
    assumption
  | inr hvu =>
    left
    assumption

instance {graph : Graph n} : CoeOut (PathBetween graph u v) (Path graph) :=
  ⟨PathBetween.path⟩

def Graph.IsConnected (graph : Graph n) : Prop :=
  ∀u v : Vertex n, Nonempty (PathBetween graph u v)

structure LongestPath (graph : Graph n) extends path : Path graph where
  isLongest : (other : Path graph) -> path.length >= other.length

instance {graph : Graph n} : CoeOut (LongestPath graph) (Path graph) :=
  ⟨LongestPath.path⟩

structure Subpath {graph : Graph n} (parent : Path graph) extends subpath : Path graph where
  isSubpath : List.IsInfix subpath.walk.vertices parent.walk.vertices

instance {graph : Graph n} {path : Path graph} : CoeOut (Subpath path) (Path graph) :=
  ⟨Subpath.subpath⟩

set_option maxHeartbeats 400000 in
-- needed for grind to finish
def Path.makeSubpathBetween {graph : Graph n} :
    (path : Path graph)
    -> (u v : Vertex n)
    -> u ∈ path
    -> v ∈ path
    -> { subpath : Subpath path // subpath.IsPathBetween u v } := by
  intro path u v hu hv
  let vs := path.walk.vertices
  -- find u and v in path
  let finIdxOf (x : Vertex n) (hx : x ∈ path) : { i : Fin vs.length // vs[i] = x } := by
    let opti := vs.finIdxOf? x
    have hnotNone : opti ≠ none := by
      unfold opti
      intro hnone
      exact List.finIdxOf?_eq_none_iff.mp hnone hx
    cases h : opti with
    | none =>
      apply False.elim
      exact hnotNone h
    | some i =>
      constructor
      -- maybe even return everything?
      exact List.finIdxOf?_eq_some_iff.mp h |>.left
  let ⟨i, hi⟩ := finIdxOf u hu
  let ⟨j, hj⟩ := finIdxOf v hv
  -- slice path between u and v
  let lower := Nat.min i j
  let upper := Nat.max i j
  let vertexCount := upper - lower + 1
  let vertices := vs.drop lower |>.take vertexCount
  -- prove slice is subpath
  have isSubpath : vertices.IsInfix vs := by
    unfold List.IsInfix
    use vs.take lower, vs.drop (lower + vertexCount)
    unfold vertices
    simp
  have isNonempty : vertices ≠ [] := by grind
  have hasAdjacentVertices : List.IsChain (HasEdgeBetween graph) vertices :=
    path.walk.hasAdjacentVertices.infix isSubpath
  have isNonRepeating : List.Nodup vertices :=
    List.Nodup.sublist isSubpath.sublist path.isNonRepeating
  -- construct subpath between u and v
  let walk : Walk graph := { vertices, isNonempty, hasAdjacentVertices }
  let subpath : Subpath path := { walk, isSubpath, isNonRepeating }
  constructor
  case val => exact subpath
  -- prove that constructed subpath is path between u and v
  case property =>
    cases Nat.decLt i j with
    | isTrue iLtj =>
      have uhead : vertices.head isNonempty = u := by
        grind only [= min_def, = Fin.getElem_fin, = List.head_eq_getElem, = List.getElem_take,
          = List.getElem_drop]
      have vlast : vertices.getLast isNonempty = v := by
        grind only [= min_def, = max_def, = Fin.getElem_fin, = Lean.Grind.toInt_fin,
          = List.take_add, = List.getLast_eq_getElem, = List.length_take, = List.getElem_take,
          = List.getLast_append, = List.length_append, = List.getElem_append,
          = List.length_drop, = List.getElem_drop, → List.nil_of_isEmpty]
      left
      split_ands
      · unfold Walk.startPoint
        exact uhead
      · unfold Walk.endPoint
        exact vlast
    | isFalse iGej =>
      simp at iGej
      have vhead : vertices.head isNonempty = v := by
        grind only [= min_def, = Fin.getElem_fin, = List.head_eq_getElem, = List.getElem_take,
        = List.getElem_drop]
      have ulast : vertices.getLast isNonempty = u := by
        grind
      right
      split_ands
      · unfold Walk.startPoint
        exact vhead
      · unfold Walk.endPoint
        exact ulast

lemma path_includes_subpath (path : Path graph) (subpath : Subpath path) :
    ∀v ∈ (subpath : Path graph), v ∈ path := by
  intro v hv
  change v ∈ subpath.walk.vertices at hv
  change v ∈ path.walk.vertices
  obtain ⟨_, _, hinfix⟩ := subpath.isSubpath
  rw [← hinfix]
  simp [hv]

theorem isChain_reverse_of_symm (hsymm : Symmetric R) :
    ∀ l : List _, List.IsChain R l -> List.IsChain R l.reverse := by
  intro l hchain
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp
      have : ys.reverse ++ [y] = (y :: ys).reverse := by simp
      rw [this]
      split_ands
      · exact ih hchain.tail
      · apply hsymm
        exact hchain.rel_head

def Walk.reverse {graph : Graph n} (walk : Walk graph) :
    { reversedWalk : Walk graph // reversedWalk.vertices = walk.vertices.reverse }:= by
  constructor
  case val =>
    constructor
    case vertices => exact walk.vertices.reverse
    case isNonempty => simp [walk.isNonempty]
    case hasAdjacentVertices =>
      apply isChain_reverse_of_symm edge_symm walk.vertices
      exact walk.hasAdjacentVertices
  case property =>
    simp

lemma Walk.start_point_reverse {graph : Graph n} (w : Walk graph) :
    (w.reverse).val.startPoint = w.endPoint := by
  simp [Walk.startPoint, Walk.endPoint, Walk.reverse]

lemma Walk.end_point_reverse {graph : Graph n} (w : Walk graph) :
    (w.reverse).val.endPoint = w.startPoint := by
  simp [Walk.startPoint, Walk.endPoint, Walk.reverse]

def Path.reverse {graph : Graph n} (path : Path graph) :
    { reversedPath : Path graph // reversedPath.walk.vertices = path.walk.vertices.reverse } := by
  have ⟨reversedWalk, hreversedWalk⟩ := path.walk.reverse
  constructor
  case val =>
    constructor
    case walk => exact reversedWalk
    case isNonRepeating =>
      apply List.Nodup.perm
      · exact path.isNonRepeating
      · simp [hreversedWalk]
  case property => simp [hreversedWalk]

def Path.orient (p : Path graph) (hp : p.IsPathBetween u v) :
    { orientedPath : Path graph //
      orientedPath.walk.startPoint = u ∧ orientedPath.walk.endPoint = v } := by
  by_cases hs : p.walk.startPoint = u
  · have he : p.walk.endPoint = v := by
      cases hp with
      | inl huv => exact huv.right
      | inr hvu =>
        have hueqv : u = v := hs.symm.trans hvu.left
        rw [hueqv] at hvu
        exact hvu.right
    exact ⟨p, hs, he⟩
  · have hvu : p.walk.startPoint = v ∧ p.walk.endPoint = u := by
      cases hp with
      | inl huv => exact hs huv.left |>.elim
      | inr hvu => exact hvu
    refine ⟨p.reverse, ?_, ?_⟩
    · have := Walk.start_point_reverse p.walk
      simp only [Path.reverse]
      rw [this]
      exact hvu.right
    · have := Walk.end_point_reverse p.walk
      simp only [Path.reverse]
      rw [this]
      exact hvu.left

def OnlyCommon {graph : Graph n} (v : Vertex n) (p1 : Path graph) (p2 : Path graph) : Prop :=
  ∀ x ∈ p1, x ∈ p2 -> x = v

-- TODO: finish this
def Path.append
  (p1 : Path graph) (p2 : Path graph)
  (hp1 : p1.IsPathBetween u v) (hp2 : p2.IsPathBetween v w)
  (hvOnlyCommon : OnlyCommon v p1 p2) :
    { p : Path graph // p.IsPathBetween u w ∧ p.length = p1.length + p2.length } := by
  sorry
  /- let p : Path graph := by -/
  /-   constructor -/
  /-   case walk => -/
  /-     constructor -/
  /-     case vertices => exact p1.walk.vertices ++ p2.walk.vertices.tail -/
  /-     case isNonempty => simp [p1.walk.isNonempty] -/
  /-     case hasAdjacentVertices => -/
  /-       rw [List.isChain_append] -/
  /-       split_ands -/
  /-       · exact p1.walk.hasAdjacentVertices -/
  /-       · exact p2.walk.hasAdjacentVertices.tail -/
  /-       · -/
  /-         simp [List.getLast?_eq_some_getLast, p1.walk.isNonempty] at hx -/




-- TODO: prove that there exists a subpath from endVertex or from startVertex to x with at least half the path length
theorem dist_to_start_or_end_geq_half_length :
    (path : Path graph)
    -> (hv : v ∈ path)
    -> (let subpathToEnd := path.makeSubpathBetween v path.walk.endPoint
          hv (path_contains_end_point path) |>.val
        let subpathToStart := path.makeSubpathBetween v path.walk.startPoint
          hv (path_contains_start_point path) |>.val
        subpathToEnd.length ≥ path.length / 2
        ∨ subpathToStart.length ≥ path.length / 2) := by
  intro path hv
  let ⟨subpathToEnd, hsubpathToEnd⟩ := path.makeSubpathBetween v path.walk.endPoint
    hv (path_contains_end_point path)
  let ⟨subpathToStart, hsubpathToStart⟩ := path.makeSubpathBetween v path.walk.startPoint
    hv (path_contains_start_point path)
  sorry

/- theorem longest_paths_shared_vertex : -/
/-   (graph : Graph n) -/
/-   -> graph.IsConnected -/
/-   -> (longestPath1 longestPath2 : LongestPath graph) -/
/-   -> ∃v ∈ (longestPath1 : Path graph), v ∈ (longestPath2 : Path graph) -/
/-   := by -/
/-     intro graph hConn p1 p2 -/
/-     by_contra hNoOverlap -/
/-     let v1 := p1.path.walk.startPoint -/
/-     let v2 := p2.path.walk.endPoint -/
/-     obtain ⟨p⟩ := hConn v1 v2 -/
    -- x last vertex in p from p1

    /- let pfromx := p.path.walk.vertices.reverse.dropWhile (· ∉ p1.path.walk.vertices) |>.reverse -/
    /- have : pfromx. -/

    -- y first vertex after x in p from p2

def p1 := [1, 2, 3, 4, 5]
#eval [5, 4, 3, 6, 7, 9, 10, 11, 12].reverse.dropWhile (· ∉ p1) |>.reverse

end Graphs
