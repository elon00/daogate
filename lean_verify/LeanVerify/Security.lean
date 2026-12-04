import LeanVerify.Invariants
namespace LeanVerify
theorem daogate_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : daogateMint st amt val = none := by
  simp [daogateMint, hLock]

theorem daogate_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * daogateUnitCostWei) : daogateMint st amt val = none := by
  unfold daogateMint
  simp [Nat.not_le_of_lt hUnder]

theorem daogate_zero_owner_rejected (st : ContractState) :
    daogateAcceptOwner st 0 = none := by
  simp [daogateAcceptOwner]
end LeanVerify
