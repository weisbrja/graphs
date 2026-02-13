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

structure PathBetween (graph : Graph n) (u v : Vertex n) extends path : Path graph where
  endpoint1 : path.walk.startPoint = u
  endpoint2 : path.walk.endPoint = v

def IsConnected (graph : Graph n) : Prop :=
  ∀(u v : Vertex n), Nonempty (PathBetween graph u v)

structure LongestPath (graph : Graph n) extends path : Path graph where
  isLongest : (other : Path graph) -> path.length >= other.length

structure Subpath (parent : Path graph) extends subpath : Path graph where
  isSubpath : List.IsInfix subpath.walk.vertices parent.walk.vertices

def makeSubpath {graph : Graph n} :
    (path : Path graph)
    -> (u v : Vertex n)
    -> (u ∈ path)
    -> (v ∈ path)
    -> Subpath path := by
  intro path u v hu hv
  let vs := path.walk.vertices

  let finIdxOf (x : Vertex n) (hx : x ∈ path) : Fin vs.length := by
    let opti := vs.finIdxOf? x
    have hnotNone : opti ≠ none := by
      unfold opti
      intro hnone
      have : x ∉ vs := List.finIdxOf?_eq_none_iff.1 hnone
      exact this hx
    cases h : opti with
    | none => exact False.elim (hnotNone h)
    | some i => exact Option.get opti (Option.isSome_of_eq_some h)

  let i := finIdxOf u hu
  let j := finIdxOf v hv
  let lower := Nat.min i j
  let higher := Nat.max i j

  have hle : lower ≤ higher := by grind

  let vertexCount := higher - lower + 1
  have hvertexCountPos : vertexCount > 0 := by grind
  let vertices := vs.drop lower |>.take vertexCount
  have hisInfix : vertices.IsInfix vs := by
    unfold List.IsInfix
    use vs.take lower, vs.drop (lower + vertexCount)
    unfold vertices
    simp

  -- TODO: continue here
  sorry
  /- have hvertexLenEqCount : vertices.length = vertexCount := by -/
  /-   simp [List.length_take] -/
  /- have hisNonempty : vertices ≠ [] := by -/
  /--/
  /--/
  /--/
  /- let walk : Walk graph := { vertices,  } -/
  /- let subpath : Subpath path := { walk, } -/
  /- sorry -/

-- TODO: prove that there exists a subpath from endVertex or from startVertex to x with at least half the path length
/- lemma distToVertexGeqHalfLength : (path : Path graph) -> ∀v ∈ path.walk.vertices,  -/

theorem longest_paths_shared_vertex :
  (graph : Graph n)
  -> IsConnected graph
  -> (longestPath1 longestPath2 : LongestPath graph)
  -> ∃v ∈ longestPath1 ∧ v ∈ longestPath2
  := by
    intro graph hConn p1 p2
    by_contra hNoOverlap
    let v1 := p1.path.walk.endVertex
    let v2 := p2.path.walk.startVertex
    obtain ⟨p⟩ := hConn v1 v2
    -- x last vertex in p from p1

    /- let pfromx := p.path.walk.vertices.reverse.dropWhile (· ∉ p1.path.walk.vertices) |>.reverse -/
    /- have : pfromx. -/

    -- y first vertex after x in p from p2

def p1 := [1, 2, 3, 4, 5]
#eval [5, 4, 3, 6, 7, 9, 10, 11, 12].reverse.dropWhile (· ∉ p1) |>.reverse

end Graphs
