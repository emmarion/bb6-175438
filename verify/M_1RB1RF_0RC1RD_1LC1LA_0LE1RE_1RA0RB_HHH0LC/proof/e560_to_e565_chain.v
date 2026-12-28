(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e197_to_e356_size e270_to_e615_leaf e306_to_e534_residue e558_to_e583_call.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e560_request.
Import lin3e540_visit lin3e558_action lin3e521_scale.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma order_action P r a p z b e w :
 actionAt P r a p z b e w -> p<=e.
Proof.
 intro V. destruct V.
 - lia.
 - exact (Nat.lt_le_incl _ _ (short_grows j p)).
 - unfold dbHeight,lin3e371_end.endHeight. lia.
Qed.
End lin3e560_request.

Module lin3e565_chain.
Import List lin3e560_request lin3e558_chain.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma actions_order P f u q a p z b e w :
 rowActions P f u q a p z b e w -> p<=e.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z V.
 - destruct V as (_ & -> & _). lia.
 - destruct V as (d & g & v & T & A).
   exact (Nat.le_trans _ _ _ (order_action _ _ _ _ _ _ _ _ T) (IH _ _ _ _ A)).
Qed.
End lin3e565_chain.
