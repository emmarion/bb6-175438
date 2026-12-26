From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3d31_child lin3e35_kap lin3e36_res lin3e17_any lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e15_psi lin3c3_marker lin3e197_turn lin3c9_glue lin3e93_sweep lin3e197_span lin3e204_digits lin3e93_hd0 lin3e204_body lin3e204_room lin3e82_tok.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition back ka i x : sst := (KE,[0],PbK ka,backI (PbK ka) (atV ka i) x).
Theorem normalize ka i X n h b K c x Z j :
 3<=ka -> S i<=i0K ka -> opening_result ka i X n h b K c x Z j ->
 exists W G k, Rep (back ka i x) W G /\ okG W /\ (1<=idx W)%N /\
  forall l y r,
  resume l (c7toks (keyE h) b++K) (3+n) x y r -[tm]->*
  cfgS (back ka i x) W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> postY y r).
Proof.
 intros A I ((Stop & _ & C & T & _) & D & _).
 destruct (room ka i c x A I C D) as (Q & M & P & F).
 destruct (saved _ _ _ _ _ _ _ _ Stop P T) as (U & L & E & J).
 destruct (lin3e204_body.stats _ _ _ L E P) as (InvU & Pot & Len & V).
 pose proof (p4pos (P0K ka)). rewrite <- p4_eq in H.
 unfold debit in M. unfold backI in F.
 assert (B:(0<p4 (S (PbK ka)))%Z) by (rewrite p4_eq;apply p4pos).
 destruct (finish2c tE _ _ _ (or_introl eq_refl) InvU Pot Len Q ltac:(lia))
   as (a & W & k & d & Ha & Ok & Id & Lw & EwW & Cd & R).
 pose proof (Ew_ub W) as Upper. rewrite Lw,<-p4_eq in Upper.
 rewrite <-p4_eq in EwW.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in EwW by lia;lia).
 subst a. exists W,(N.of_nat (x-2-d)),k. split.
 - split;[intro O;subst W;discriminate || (cbn in Lw;lia)|].
   split;[exact Lw|]. split;[reflexivity|].
   unfold Eh,backI. cbn [hv]. rewrite Lw,<-p4_eq. pose proof (base_scale (P0K ka)). unfold PbK in *. lia.
 - split;[exact Ok|]. split;[exact Id|].
   intros l y r. rewrite J,body by lia. rewrite Nat2N.id.
   replace (x-2) with (d+(x-2-d)) at 1 by lia. rewrite zsplit.
   exact (R l (3+n) ([S0]^^(x-2-d) *> mk6 *> postY y r)).
Qed.
