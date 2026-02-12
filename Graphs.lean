import Std.Data.HashSet
import Lean.LibrarySuggestions.Default

abbrev Vertex (n : Nat) := Fin n

structure Edge (n : Nat) where
  smaller : Vertex n
  larger : Vertex n

  isOrdered : smaller < larger

def makeEdge {n} (u : Vertex n) (v : Vertex n) (distinct : u ≠ v) : Edge n :=
  match Nat.decLt u v with
  | isTrue uLTv => { smaller := u, larger := v, isOrdered := uLTv }
  | isFalse uGEv => { smaller := v, larger := u, isOrdered := by grind  }

theorem makeEdge_symm (u v : Vertex n) : (distinct : u ≠ v) -> makeEdge u v distinct = makeEdge v u (show v ≠ u by grind) := by
  intro
  unfold makeEdge
  cases Nat.decLt u v with
  | isTrue uLTv =>
    rw [show Nat.decLt v u = isFalse (by grind) by grind]
  | isFalse _ =>
    rw [show Nat.decLt v u = isTrue (by grind) by grind]

structure Graph (n : Nat) where
  edges : Edge n -> Bool

def empty (n : Nat) : Graph n := { edges := λ_ => false }

def complete (n : Nat) : Graph n := { edges := λ_ => true }

structure HasEdgeBetween (graph : Graph n) (u v : Vertex n) : Prop where
  distinct : u ≠ v
  hasEdge : graph.edges (makeEdge u v distinct) = true

theorem edge_symm : HasEdgeBetween graph u v -> HasEdgeBetween graph v u := by
  intro uvEdge
  constructor
  case distinct =>
    simp [eq_comm, uvEdge.distinct]
  case hasEdge =>
    rw [makeEdge_symm]
    exact uvEdge.hasEdge

inductive ValidWalk (graph : Graph n) : List (Vertex n) -> Prop where
  | OneVertexValid : (vertices = [v]) -> ValidWalk graph vertices
  | StepValid
     : (edgeValid : HasEdgeBetween graph u v)
    -> (restValid : ValidWalk graph (v :: rest))
    -> vertices = (u :: v :: rest)
    -> ValidWalk graph vertices

structure Walk (graph : Graph n) where
  vertices : List (Vertex n)
  isValidWalk : ValidWalk graph vertices

theorem walk_nonempty : (walk : Walk graph) -> walk.vertices ≠ [] := by
  intros walk
  cases walk.isValidWalk with
  | OneVertexValid isOne =>
    rw [isOne]
    simp
  | StepValid _ _ atLeastTwoElements =>
    rw [atLeastTwoElements]
    simp

def startVertex {graph : Graph n} (walk : Walk graph) : Vertex n :=
  List.head walk.vertices (walk_nonempty walk)

def endVertex {graph : Graph n} (walk : Walk graph) : Vertex n :=
  List.getLast walk.vertices (walk_nonempty walk)

structure Path (graph : Graph n)  where
  walk : Walk graph
  isNonRepeating : List.Nodup walk.vertices

structure PathBetween (graph : Graph n) (u : Vertex n) (v : Vertex n) where
  path : Path graph
  firstEndpoint : startVertex path.walk = u
  secondEndpoint : endVertex path.walk = v

structure IsConnected {n} (graph : Graph n) where
  getPath : (u v : Vertex n) -> PathBetween graph u v

def length (path : Path graph) : Nat := path.walk.vertices.length

structure LongestPath (graph : Graph n) where
  path : Path graph
  isLongest : (otherPath : Path graph) -> length path >= length otherPath

theorem longest_paths_shared_vertex
   : {graph : Graph n}
  -> (longestPath1 longestPath2 : LongestPath graph)
  -> ∃(v : Vertex n),
       v ∈ longestPath1.path.walk.vertices
    /\ v ∈ longestPath2.path.walk.vertices
  := by
    sorry
