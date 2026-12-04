import LeanVerify.Correctness
namespace LeanVerify
def relayporInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (relayporMint relayporInit 2 (2 * relayporUnitCostWei)).isSome = true := by decide
example : relayporMint { relayporInit with locked := 2 } 1 relayporUnitCostWei = none := by decide
example : relayporAcceptOwner relayporInit 0 = none := by decide
end LeanVerify
