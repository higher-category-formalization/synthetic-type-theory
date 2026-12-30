import Foundation.RSTT.Simplicial.Segal.Characterization
import Foundation.RSTT.Simplicial.Segal.Units
import Foundation.RSTT.Simplicial.Segal.Explicit
import Foundation.RSTT.Simplicial.Segal.Homotopies
import Foundation.RSTT.Simplicial.Segal.Associativity
import Foundation.RSTT.Simplicial.Segal.Interchange
import Foundation.RSTT.Simplicial.Segal.Coherence
import Foundation.RSTT.Simplicial.Segal.Anodyne
import Foundation.RSTT.Simplicial.Segal.Split.Inner
import Foundation.RSTT.Simplicial.Segal.BoundaryPaths

/-!
# Segal types

Open `RSTT.Simplicial.Segal` for directed edges, the type of composites
and the Segal condition. `theorem55` supplies both internal implications.
The two forms of 5.6 use distinct, explicit extensionality premises.
`rule56Pi` and `rule56Shape` bind them in the object language.
`associativity` comes with the tetrahedron in `canonicalTriple`.
Use `theorem510` and `theorem512` for paths as triangles and
`Composition.interchange` for horizontal and vertical composition.
`Coherence.theorem516` fills the tetrahedron with the prescribed fourth face.
`InnerAnodyne` and `InnerAnodyne.productRule` implement 5.19 and 5.20.
`Split.omit1` and `Split.omit2` give 5.21. `Coherence.theorem522`
classifies tetrahedra with all four faces prescribed.
-/
