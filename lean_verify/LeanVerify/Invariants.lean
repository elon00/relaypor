import LeanVerify.Transitions
namespace LeanVerify
def relayporSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= relayporMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
