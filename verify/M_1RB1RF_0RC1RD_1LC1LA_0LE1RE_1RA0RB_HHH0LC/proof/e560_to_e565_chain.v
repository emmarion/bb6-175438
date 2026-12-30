(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e197_to_e356_size e237_to_xx0_contact e270_to_e615_leaf e306_to_e534_residue e558_to_e583_call.
From L3 Require lin3e582_flow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e560_request.
Import lin3e582_flow lin3e583_pass.
Local Open Scope nat_scope.
Lemma route_steps fees P f Q q a p z b e w :
 rowPlan fees P f Q q a p z b e w -> p<=e.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z A.
 - destruct A as (_ & -> & _). lia.
 - destruct A as (g & h & t & V & T). exact (Nat.le_trans _ _ _
     (route_order fees _ _ _ _ _ _ _ _ V) (IH _ _ _ _ T)).
Qed.
End lin3e560_request.

Module lin3e565_chain.
Import lin3e521_scale lin3e577_tick lin3e582_flow.
Local Open Scope nat_scope.
(* Both turns strictly increase height. At unchanged height only
   an ascent is possible, which also preserves the flag. *)
Lemma flat_step {F P r a p z b e w} :
 rowStep F P r a p z b e w -> e<=p -> a=b /\ p=e /\ goesUp P r z w.
Proof.
 intros A L. destruct A.
 - exact (conj eq_refl (conj eq_refl H)).
 - pose proof (short_grows j p). unfold e in L. lia.
 - unfold dbHeight,lin3e371_end.endHeight in L. lia.
Qed.
End lin3e565_chain.
