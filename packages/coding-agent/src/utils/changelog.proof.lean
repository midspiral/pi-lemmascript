import «changelog.def»

set_option velvet.semantics.termination "total"

namespace LS.changelog

prove_correct compareVersions by
  velvet_vcgen [compareVersions] with finish [Pure.compareVersions]

end LS.changelog
