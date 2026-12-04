import LeanVerify.Security
namespace LeanVerify
theorem daogate_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : daogateMint st amt val = some st') :
    st'.totalSupply <= daogateMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold daogateMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem daogate_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : daogateMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold daogateMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
