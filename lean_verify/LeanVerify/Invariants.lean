import LeanVerify.Transitions
namespace LeanVerify
def daogateSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= daogateMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
