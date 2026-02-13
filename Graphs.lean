import Std.Data.HashSet
import Mathlib
import Lean.LibrarySuggestions.Default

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

theorem makeEdge_symm (u v : Vertex n) : (distinct : u ≠ v)
    -> makeEdge u v distinct = makeEdge v u (show v ≠ u by grind) := by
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

structure IsPathBetween {graph : Graph n} (path : Path graph) (u v : Vertex n) : Prop where
  endpoint1 : path.walk.startPoint = u ∨ path.walk.endPoint = u
  endpoint2 : path.walk.startPoint = v ∨ path.walk.endPoint = v

structure PathBetween (graph : Graph n) (u v : Vertex n) extends path : Path graph where
  between : IsPathBetween path u v

theorem path_between_symm (graph : Graph n) (path : Path graph) :
    Symmetric (IsPathBetween path) := by
  intro u v betweenuv
  exact { endpoint1 := betweenuv.endpoint2, endpoint2 := betweenuv.endpoint1 }

instance {graph : Graph n} : CoeOut (PathBetween graph u v) (Path graph) :=
  ⟨PathBetween.path⟩

def Graph.IsConnected (graph : Graph n) : Prop :=
  ∀(u v : Vertex n), Nonempty (PathBetween graph u v)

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
def makeSubpathBetween {graph : Graph n} :
    (path : Path graph)
    -> (u v : Vertex n)
    -> u ∈ path
    -> v ∈ path
    -> { subpath : Subpath path // IsPathBetween (subpath : Path graph) u v } := by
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
        constructor
        · left
          unfold Walk.startPoint
          exact uhead
        · right
          unfold Walk.endPoint
          exact vlast
      | isFalse iGej =>
        simp at iGej
        have vhead : vertices.head isNonempty = v := by
          grind only [= min_def, = Fin.getElem_fin, = List.head_eq_getElem, = List.getElem_take,
          = List.getElem_drop]
        have ulast : vertices.getLast isNonempty = u := by grind
        constructor
        · right
          unfold Walk.endPoint
          exact ulast
        · left
          unfold Walk.startPoint
          exact vhead

-- TODO: prove that there exists a subpath from endVertex or from startVertex to x with at least half the path length
/- lemma distToVertexGeqHalfLength : (path : Path graph) -> ∀v ∈ path.walk.vertices,  -/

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
