From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3d27_death lin3d31_child lin3e35_kap lin3e36_res lin3e17_any lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e15_psi lin3c3_marker lin3e197_turn lin3e197_bounds lin3c9_glue lin3e93_sweep lin3d0_closure lin3e204_digits lin3e93_hd0 lin3e205_collision lin3e204_room lin3e204_normal lin3e204_body lin3e205_fall lin3e82_tok.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fourth ka i : sst :=
 (KE,[0],PbK ka,(2*p4 (S (P0K ka))-2-2*atV ka i)%Z).
Lemma start4 ka i :
 3<=ka -> S i<=i0K ka ->
 let x:=left3 (P0K ka) in let q:=PbK ka in let V:=atV ka i in
 1<=q /\ debit q+2<=x /\ (0<V /\ p4 (P0K ka) <= backI q V x)%Z /\
 back ka i x=fourth ka i.
Proof.
 intros A B x q V. pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (exp_room (P0K ka) ltac:(lia)).
 pose proof (first_room _ _ A B). pose proof (gap_range _ _ A B).
 pose proof (p4_eq (P0K ka)). pose proof (p4_eq (S (P0K ka))).
 pose proof (p4S (P0K ka)).
 unfold back,fourth,q,x,V,backI,atV,left3,PbK. rewrite base_scale.
 repeat split;try lia. f_equal. lia.
Qed.
Lemma single_body W x l n r : 3<=x ->
 lin3w_wipe.cfgr l n (fold_left (fun w t=>wstep t w)
   ([2;x]++lin3k_phi.stk (1::dg W)) [Tp]) r =
 cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> r).
Proof.
 intro H. rewrite fold_left_app. cbn [fold_left]. unfold lin3r_round.wstep.
 replace (x-2) with (S (x-3)) by lia.
 change (lin3w_wipe.cfgr l n (lin3w_episodes.fw (lin3k_phi.stk (1::dg W))
   (repeat Tp (S (x-3))++[T1;T0])) r =
  cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(S (x-3)) *> mk6 *> r)).
 erewrite fw_walk by (apply walk_stk;[discriminate|reflexivity]).
 cbn [tl0 repeat app inc_head].
 unfold lin3w_wipe.cfgr,lin3w_wipe.CHr,cfgR,lin3t_round.CHr.
 rewrite rs_app,rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Theorem wake4 ka i X n h b K c :
 3<=ka -> S i<=i0K ka -> opening_data ka i X n h b K c ->
 exists W G k, Rep (fourth ka i) W G /\ okG W /\ (1<=idx W)%N /\
  forall l r,
  lin3w_wipe.CHr (below l n h b K) [2;left3 (P0K ka)] [Tp] r -[tm]->*
  cfgS (fourth ka i) W l (3*k+(3+n)) ([S0]^^(N.to_nat G) *> mk6 *> r).
Proof.
 intros A I (Stop & _ & C & T & Hstack).
 destruct (start4 ka i A I) as (Q & M & (P & F) & E4).
 rewrite <- E4. set (x:=left3 (P0K ka)) in *.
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
   intros l r. unfold below. rewrite lin3d27_death.CHr_ls. rewrite (app_assoc (c7toks (keyE h) b) K [0;3+n]).
   eapply evstep_trans; [exact (lin3w_wipe.resume_parent l (3+n) (c7toks (keyE h) b++K) [2;x] [Tp] r ltac:(repeat constructor;lia) Hstack eq_refl)|].
   rewrite J,single_body by lia. rewrite Nat2N.id.
   replace (x-2) with (d+(x-2-d)) at 1 by lia. rewrite zsplit.
   exact (R l (3+n) ([S0]^^(x-2-d) *> mk6 *> r)).
Qed.
