import LeanVerify.Correctness
namespace LeanVerify
def daogateInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (daogateMint daogateInit 2 (2 * daogateUnitCostWei)).isSome = true := by decide
example : daogateMint { daogateInit with locked := 2 } 1 daogateUnitCostWei = none := by decide
example : daogateAcceptOwner daogateInit 0 = none := by decide
end LeanVerify
