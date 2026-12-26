From L3 Require lin3e626_kind lin3h61_kind lin3h62_rows.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Definition nextCase (s:lin3e626_kind.suffixKind) (rho e q:nat) (s':lin3e626_kind.suffixKind) (p':nat) :=
 (s=lin3e626_kind.DeathTrain /\ s'=lin3e626_kind.PlainB /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.PlainB /\ Nat.even rho=true /\ s'=lin3e626_kind.DeathTrain /\ p'+2=e+q+1) \/
 (s=lin3e626_kind.PlainB /\ Nat.even rho=false /\ s'=lin3e626_kind.FrozenV /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.FrozenV /\ Nat.even rho=true /\ s'=lin3e626_kind.PlainB /\ p'+2=e+q+3) \/
 (s=lin3e626_kind.FrozenV /\ Nat.even rho=false /\ s'=lin3e626_kind.DeathTrain /\ p'+2=e+q+3).
Lemma next_case kd sk pk t e1 q rho : lin3h62_rows.kindCase kd sk pk t e1 ->
 nextCase sk rho e1 q (lin3e626_kind.nextKind sk rho) (lin3e626_kind.nextSize sk pk q rho).
Proof.
 intro Cs. apply (lin3h61_kind.next_three sk pk q rho e1).
 destruct Cs as [(_ & A & B & _)|[(_ & A & B & _)|(_ & A & B & _)]];[left|right;left|right;right];exact (conj A B).
Qed.
