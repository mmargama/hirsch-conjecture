import Hirsch13.SeedCoordinates
import Hirsch13.Certificates.Soundness
import Hirsch13.Data.DimensionCheck

namespace Hirsch13

theorem seed_fullDimensional : seed.FullDimensional :=
  Certificates.fullDimension_sound Data.vertices Data.fullDimension Data.fullDimension_valid

theorem first_listed_facet_sound :
    seed.IsFacet (Certificates.faceOf Data.vertices (Data.facets 0)) :=
  Certificates.facet_sound Data.vertices (Data.facets 0) Data.firstFacet_valid

end Hirsch13
