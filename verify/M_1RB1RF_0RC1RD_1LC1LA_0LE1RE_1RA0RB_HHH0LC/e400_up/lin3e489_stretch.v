From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e485_slack lin3e35_mwin lin3e35_wok.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stretch p t n := p ++ repeat pB n ++ t.
Lemma stretch_len p t n : length (stretch p t n)=(length p+(n+length t))%nat.
Proof. unfold stretch. rewrite !length_app,repeat_length. reflexivity. Qed.
Lemma copies n t :
 3*Tv (repeat pB n++t)+8*4^N.of_nat (length t)=
 8*4^N.of_nat (length t)*4^N.of_nat n+3*Tv t.
Proof.
 induction n as [|n IH].
 - change (3*Tv t+8*4^N.of_nat (length t)=8*4^N.of_nat (length t)*1+3*Tv t). ring.
 - cbn [repeat app Tv tdg]. rewrite length_app,repeat_length.
   rewrite !Nat2N.inj_succ,!N.pow_succ_r',Nat2N.inj_add,N.pow_add_r.
   ring_simplify. ring_simplify in IH. nia.
Qed.
Lemma stretch_val p t n :
 3*Tv (stretch p t n)+8*4^N.of_nat (length t)=
 ((3*Tv p+8)*4^N.of_nat (length t))*4^N.of_nat n+3*Tv t.
Proof.
 pose proof (copies n t) as H.
 unfold stretch. rewrite (lin3e92_wok.Tv_app p),length_app,repeat_length,Nat2N.inj_add,N.pow_add_r.
 ring_simplify. ring_simplify in H. nia.
Qed.
Lemma stretch_nf p t n : NF p -> NF t -> NF (stretch p t n).
Proof.
 intros P T. apply NF_app. split;[exact P|].
 induction n;[exact T|]. constructor;[reflexivity|assumption].
Qed.
Lemma stretch_ok p t n l s : NF p -> okS t=Some (l,s) -> loss p<=s ->
 okb (stretch p t n)=true.
Proof.
 intros P T L.
 assert (F:exists a b, okS (repeat pB n++t)=Some(a,b) /\ s<=b).
 { induction n as [|n [a [b [E B]]]].
   - exists l,s. split;[exact T|lia].
   - change (exists a' b',okS (pB::(repeat pB n++t))=Some(a',b') /\ s<=b').
     assert (1<=a) by (rewrite (okS_len _ _ _ E);apply LpN_pos).
     cbn [okS]. rewrite E. eexists _,_. split;[reflexivity|lia]. }
 destruct F as (a & b & E & B).
 destruct (keep_slack _ P _ _ _ E ltac:(lia)) as (v & u & A & _).
 exact (okS_okb _ _ _ A).
Qed.
