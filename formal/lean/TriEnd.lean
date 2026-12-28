import TriCovered
import TriFinish

namespace SparsePowers.FrontJoin.Triangle.Direct

theorem finished : TriangleCheck := all_triangle covered

theorem buckets : BucketCheck := triangle_iff_buckets.mp finished

theorem front_from_graph (graph : OtherExclusions) (unique : OtherUnique) : Front startPeriod :=
  front_of_exclusions finished graph unique

#print axioms finished
#print axioms buckets
#print axioms front_from_graph
end SparsePowers.FrontJoin.Triangle.Direct
