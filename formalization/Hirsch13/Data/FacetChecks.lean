import Mathlib.Tactic.FinCases
import Hirsch13.Data.FacetChecks.Chunk000
import Hirsch13.Data.FacetChecks.Chunk001
import Hirsch13.Data.FacetChecks.Chunk002
import Hirsch13.Data.FacetChecks.Chunk003
import Hirsch13.Data.FacetChecks.Chunk004
import Hirsch13.Data.FacetChecks.Chunk005
import Hirsch13.Data.FacetChecks.Chunk006
import Hirsch13.Data.FacetChecks.Chunk007
import Hirsch13.Data.FacetChecks.Chunk008
import Hirsch13.Data.FacetChecks.Chunk009
import Hirsch13.Data.FacetChecks.Chunk010
import Hirsch13.Data.FacetChecks.Chunk011
import Hirsch13.Data.FacetChecks.Chunk012
import Hirsch13.Data.FacetChecks.Chunk013
import Hirsch13.Data.FacetChecks.Chunk014
import Hirsch13.Data.FacetChecks.Chunk015
import Hirsch13.Data.FacetChecks.Chunk016
import Hirsch13.Data.FacetChecks.Chunk017
import Hirsch13.Data.FacetChecks.Chunk018
import Hirsch13.Data.FacetChecks.Chunk019
import Hirsch13.Data.FacetChecks.Chunk020

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

theorem all_facets_valid : ∀ i : Fin 164, ValidFacet vertices (facets i) := by
  intro i
  fin_cases i
  · exact facetCheck000
  · exact facetCheck001
  · exact facetCheck002
  · exact facetCheck003
  · exact facetCheck004
  · exact facetCheck005
  · exact facetCheck006
  · exact facetCheck007
  · exact facetCheck008
  · exact facetCheck009
  · exact facetCheck010
  · exact facetCheck011
  · exact facetCheck012
  · exact facetCheck013
  · exact facetCheck014
  · exact facetCheck015
  · exact facetCheck016
  · exact facetCheck017
  · exact facetCheck018
  · exact facetCheck019
  · exact facetCheck020
  · exact facetCheck021
  · exact facetCheck022
  · exact facetCheck023
  · exact facetCheck024
  · exact facetCheck025
  · exact facetCheck026
  · exact facetCheck027
  · exact facetCheck028
  · exact facetCheck029
  · exact facetCheck030
  · exact facetCheck031
  · exact facetCheck032
  · exact facetCheck033
  · exact facetCheck034
  · exact facetCheck035
  · exact facetCheck036
  · exact facetCheck037
  · exact facetCheck038
  · exact facetCheck039
  · exact facetCheck040
  · exact facetCheck041
  · exact facetCheck042
  · exact facetCheck043
  · exact facetCheck044
  · exact facetCheck045
  · exact facetCheck046
  · exact facetCheck047
  · exact facetCheck048
  · exact facetCheck049
  · exact facetCheck050
  · exact facetCheck051
  · exact facetCheck052
  · exact facetCheck053
  · exact facetCheck054
  · exact facetCheck055
  · exact facetCheck056
  · exact facetCheck057
  · exact facetCheck058
  · exact facetCheck059
  · exact facetCheck060
  · exact facetCheck061
  · exact facetCheck062
  · exact facetCheck063
  · exact facetCheck064
  · exact facetCheck065
  · exact facetCheck066
  · exact facetCheck067
  · exact facetCheck068
  · exact facetCheck069
  · exact facetCheck070
  · exact facetCheck071
  · exact facetCheck072
  · exact facetCheck073
  · exact facetCheck074
  · exact facetCheck075
  · exact facetCheck076
  · exact facetCheck077
  · exact facetCheck078
  · exact facetCheck079
  · exact facetCheck080
  · exact facetCheck081
  · exact facetCheck082
  · exact facetCheck083
  · exact facetCheck084
  · exact facetCheck085
  · exact facetCheck086
  · exact facetCheck087
  · exact facetCheck088
  · exact facetCheck089
  · exact facetCheck090
  · exact facetCheck091
  · exact facetCheck092
  · exact facetCheck093
  · exact facetCheck094
  · exact facetCheck095
  · exact facetCheck096
  · exact facetCheck097
  · exact facetCheck098
  · exact facetCheck099
  · exact facetCheck100
  · exact facetCheck101
  · exact facetCheck102
  · exact facetCheck103
  · exact facetCheck104
  · exact facetCheck105
  · exact facetCheck106
  · exact facetCheck107
  · exact facetCheck108
  · exact facetCheck109
  · exact facetCheck110
  · exact facetCheck111
  · exact facetCheck112
  · exact facetCheck113
  · exact facetCheck114
  · exact facetCheck115
  · exact facetCheck116
  · exact facetCheck117
  · exact facetCheck118
  · exact facetCheck119
  · exact facetCheck120
  · exact facetCheck121
  · exact facetCheck122
  · exact facetCheck123
  · exact facetCheck124
  · exact facetCheck125
  · exact facetCheck126
  · exact facetCheck127
  · exact facetCheck128
  · exact facetCheck129
  · exact facetCheck130
  · exact facetCheck131
  · exact facetCheck132
  · exact facetCheck133
  · exact facetCheck134
  · exact facetCheck135
  · exact facetCheck136
  · exact facetCheck137
  · exact facetCheck138
  · exact facetCheck139
  · exact facetCheck140
  · exact facetCheck141
  · exact facetCheck142
  · exact facetCheck143
  · exact facetCheck144
  · exact facetCheck145
  · exact facetCheck146
  · exact facetCheck147
  · exact facetCheck148
  · exact facetCheck149
  · exact facetCheck150
  · exact facetCheck151
  · exact facetCheck152
  · exact facetCheck153
  · exact facetCheck154
  · exact facetCheck155
  · exact facetCheck156
  · exact facetCheck157
  · exact facetCheck158
  · exact facetCheck159
  · exact facetCheck160
  · exact facetCheck161
  · exact facetCheck162
  · exact facetCheck163


end Hirsch13.Data
