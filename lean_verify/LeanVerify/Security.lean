import LeanVerify.Invariants
namespace LeanVerify
theorem relaypor_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : relayporMint st amt val = none := by
  simp [relayporMint, hLock]

theorem relaypor_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * relayporUnitCostWei) : relayporMint st amt val = none := by
  unfold relayporMint
  simp [Nat.not_le_of_lt hUnder]

theorem relaypor_zero_owner_rejected (st : ContractState) :
    relayporAcceptOwner st 0 = none := by
  simp [relayporAcceptOwner]
end LeanVerify
