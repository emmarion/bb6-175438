(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen d18_to_d26_hand e136_to_e608_balance e137_to_e293_walk e17_to_e54_endl
 e197_to_e356_size e21_to_e196_balance e221_to_e308_gate e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e357_transport.
Import lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3d27_death lin3d31_death lin3e16_res lin3e78_old lin3b1_jump lin3e82_word lin3e107_cfold
 lin3e106_width lin3e107_cons lin3e356_width lin3e93_sweep.
Lemma transport ka i A K n X :
 (forall l r,
  lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)])
    A (repeat Tp 7) (DdE *> r) -[tm]->*
  cfgR (ls l K) n (regP [0] X) (tc t1 *> r)) ->
 lsLen A+pair_width ka i+21=lsLen K+2+n+cl K1 [0] X.
Proof.
 intro R. set (J:=A++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))).
 assert (F:forall l r,
  lf C (lsL J) ([S1;S0]++rsL (repeat Tp 7)++DdE) l r -[tm]->*
  lf C (([S0;S0]++[S1]^^n)++lsL K) ([S1;S0]++rsL (regP [0] X)++tc t1) l r).
 { intros l r. specialize (R l r).
   rewrite cfgR_lf,ls_lsL in R. rewrite <- CHr_lf. unfold J.
   destruct (lin3e78_old.chk ka i) as [a W].
   destruct (lin3e78_old.chk ka (S i)) as [b U].
   cbn [resN] in R.
   rewrite <- (pass_chunk l b _ U eq_refl),<- (pass_chunk _ a _ W eq_refl) in R.
   rewrite !lin3d27_death.CHr_ls in R. unfold packetK. cbn [fst snd].
   rewrite (app_assoc A). unfold lf in *. rewrite Str_app_assoc. exact R. }
 apply width_cons in F. unfold J in F.
 rewrite !length_app,!lsL_len,!lsLen_app,!len_p1,!rsL_len,rl_rep in F.
 change (length DdE) with 14 in F.
 change (cl K1 [0] X) with (rl (regP [0] X)+length (tc t1)).
 unfold pair_width. cbn [length] in F. lia.
Qed.
End lin3e357_transport.

Module lin3e357_path.
Import lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3d26_debris lin3d31_child lin3d31_death lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e82_word
 lin3k_phi lin3e107_cfold lin3e51_wake lin3e93_sweep lin3e197_turn lin3e196_spill lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash lin3c9_glue
 lin3e106_width lin3e356_width lin3e357_left lin3e357_transport lin3e354_birth lin3e9_unit.
Definition child_span p G :=
 3*(Lp p-2)+2+cl KE [1] (W1 p)+(G-upcost p)+gap1 p+
 length (trainL (dts (p-1)))+16.
Lemma span_add p G x : drop_spec p G x -> x+span p G=child_span p G.
Proof. unfold drop_spec,span,child_span. lia. Qed.
Theorem first_span ka i : 3<=ka -> S i<=i0K ka ->
 let p:=P0K ka in
 atB ka i+child_span p (left_gap ka i (cQ (S p)))=
 lsLen (shed p)+pair_width ka i+8.
Proof.
 intros H I p. assert (P:1<=p) by (unfold p,P0K;lia).
 destruct (reaches_contact ka i H ltac:(lia)) as (X & n & h & Stop & V & R).
 destruct (spawn ka i X n h H ltac:(lia) Stop) as (b & L & c & Birth & C0 & T & _ & S0).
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
End lin3e357_path.
