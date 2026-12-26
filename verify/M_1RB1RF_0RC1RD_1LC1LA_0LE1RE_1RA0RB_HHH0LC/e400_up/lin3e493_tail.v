From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc.
Import ListNotations.
From L3 Require Import lin3e485_slack lin3e493_head.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma supported j : (2<=j<=9)%nat -> small_test j=true.
Proof.
 intro J. assert (A:forallb small_test (seq 2 8)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in A. apply A. apply in_seq. lia.
Qed.
Lemma extend_head j n : base_test j=true ->
 let p:=repeat pC n++bottom j in
 length p=(n+cut j)%nat /\ NF p /\ loss p<=64 /\ 15*Tv p+32=target j (n+cut j).
Proof.
 intro B. unfold base_test in B. rewrite andb_true_iff,N.leb_le,N.eqb_eq in B.
 induction n as [|n IH].
 - split;[apply lowW_length|]. split;[apply NF_lowW|exact B].
 - cbv zeta in IH |- *. destruct IH as (L & F & U & E).
   change (repeat pC (S n)++bottom j) with (pC::(repeat pC n++bottom j)).
   split;[cbn [length];lia|]. split;[constructor;[reflexivity|exact F]|].
   split;[exact U|]. cbn [Tv tdg]. rewrite L.
   change (S n+cut j)%nat with (S (n+cut j)). unfold target in *.
   rewrite Nat2N.inj_succ,N.pow_succ_r'. lia.
Qed.
Theorem widths j d : small_test j=true -> exists q p,prefix_ok j d q p.
Proof.
 intro A. unfold small_test in A. rewrite andb_true_iff,forallb_forall in A.
 destruct A as [B T]. destruct (lt_dec d (cut j)) as [D|D].
 - specialize (T d ltac:(apply in_seq;lia)). apply existsb_exists in T.
   destruct T as (q & Q & V). apply in_seq in Q. exists q. apply try_sound;[lia|exact V].
 - set (n:=(d-cut j)%nat). replace d with (n+cut j)%nat by (unfold n;lia).
   destruct (extend_head j n B) as (L & F & U & E).
   set (p:=repeat pC n++bottom j) in *.
   exists 7%nat,(repeat pD 5++p). unfold prefix_ok.
   split;[lia|]. split;[rewrite length_app,repeat_length;lia|].
   split;[apply NF_app;split;[repeat constructor|exact F]|].
   split;[eexists _,_,_;split;[reflexivity|split;vm_compute;congruence]|].
   split;[exact U|]. exists 0. cbn [Tv tdg repeat app N.mul_0_l N.add_0_l]. now rewrite N.add_0_r.
Qed.
