From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc.
Import ListNotations.
From L3 Require Import lin3e485_slack lin3e35_wok lin3e493_head.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma prefix_slack p t l s : NF p -> safe_top p -> loss p<=s -> okS t=Some(l,s) ->
 exists l' s', okS (p++t)=Some(l',s') /\ LpN (length (p++t)-1)<=s'+1.
Proof.
 intros F (x & y & w & -> & X & Y) V T.
 set (v:=y::w) in *. clearbody v.
 inversion F as [|? ? H U];subst.
 assert (M:loss v<=s) by (destruct x;cbn [loss] in V;lia).
 destruct (keep_slack _ U t l s T M) as (b & a & R & _).
 pose proof (okS_len _ _ _ R) as Len.
 cbn [app length]. replace (S (length (v++t))-1)%nat with (length (v++t)) by lia.
 destruct x;try discriminate;try (exfalso;cbn [tdg] in X;lia).
 all: cbn [okS];rewrite R;eexists _,_;split;[reflexivity|lia].
Qed.
Lemma enough_alt t l s m : okS t=Some(l,s) -> (3<=m)%nat ->
 exists a b, okS (altT t m)=Some(a,b) /\ 64<=b.
Proof.
 intros T M. destruct m as [|[|[|m]]];try lia.
 destruct (okS_alt _ _ _ T m) as (v & E & V).
 pose proof (LpN_pos (length (altT t m))).
 cbn [altT okS]. rewrite E. eexists _,_. split;[reflexivity|lia].
Qed.
Definition body p m t := p ++ altT t m.
Definition digit p m := body p m [pB;pD].
Lemma plen j d q p m t : prefix_ok j d q p ->
 length (body p m t)=(d+q-2+(2*m+length t))%nat.
Proof. intros (_ & L & _). unfold body. rewrite length_app,L,altT_len. reflexivity. Qed.
Lemma accept_body j d q p m t l s :
 prefix_ok j d q p -> (3<=m)%nat -> okS t=Some(l,s) ->
 exists a b, okS (body p m t)=Some(a,b) /\ LpN (length (body p m t)-1)<=b+1.
Proof.
 intros (_ & _ & F & G & U & _) M T.
 destruct (enough_alt _ _ _ m T M) as (x & y & A & B).
 exact (prefix_slack p (altT t m) x y F G ltac:(lia) A).
Qed.
