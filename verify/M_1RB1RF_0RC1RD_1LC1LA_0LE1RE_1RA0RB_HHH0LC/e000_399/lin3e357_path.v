From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3d26_debris lin3d31_child lin3d31_death lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash lin3c9_glue lin3e106_width lin3e356_width lin3e357_left lin3e357_transport lin3e356_opening lin3e354_birth lin3e9_unit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem first_span ka i : 3<=ka -> S i<=i0K ka ->
 let p:=P0K ka in
 atB ka i+child_span p (left_gap ka i (cQ (S p)))=
 lsLen (shed p)+pair_width ka i+8.
Proof.
 intros H I p. assert (P:1<=p) by (unfold p,P0K;lia).
 destruct (reaches_contact ka i H I) as (X & n & h & Stop & V & R).
 destruct (spawn ka i X n h H I Stop) as (b & L & c & Birth & C0 & T & _ & S0).
 pose proof (parent_len _ _ _ _ _ _ _ _ Stop ltac:(lia) T) as PL.
 pose proof (enabled ka i c H ltac:(lia) C0) as A.
 destruct (child_path _ _ A) as (W & j & (_ & _ & J) & E).
 destruct (E 0inf 0inf) as (x & D & _).
 set (K:=c7toks (keyE h) b++L++[0;3+n]) in *.
 assert (F:forall l r,
  lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)])
    (shed p) (repeat Tp 7) (DdE *> r) -[tm]->*
  cfgR (ls l ([2;x]++K)) j (regP [0] W) (tc t1 *> r)).
 { intros l r. destruct (E (ls l K) r) as (u & U & Run).
   assert (u=x) by (unfold drop_spec in U,D;clear - U D;lia). subst u.
   rewrite lin3d26_debris.ls_app'.
   eapply evstep_trans;[apply progress_evstep;exact (proj1 (two_chunks ka i l (DdE *> r) H ltac:(lia)))|].
   eapply evstep_trans;[apply R|]. eapply evstep_trans;[apply progress_evstep;apply S0|].
   exact (progress_evstep _ _ _ Run). }
 pose proof (transport _ _ _ _ _ _ F) as Q. rewrite lsLen_app in Q. cbn [lsLen] in Q.
 pose proof (span_add _ _ _ D) as B. fold p in B,J.
 rewrite <- (birth_round p c P Birth). clear - PL J Q B. lia.
Qed.
