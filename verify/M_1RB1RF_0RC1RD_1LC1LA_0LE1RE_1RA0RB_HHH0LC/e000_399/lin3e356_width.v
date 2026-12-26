From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3d27_death lin3e13_turn lin3e16_res lin3e78_old lin3b1_jump lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e205_pair lin3e106_width lin3e107_cons lin3e205_turn lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition packetK (ch:nat*list ps) := chK (snd ch)++[0;fst ch].
Definition pair_width ka i :=
 lsLen (packetK (lin3e78_old.chk ka i))+lsLen (packetK (lin3e78_old.chk ka (S i))).
Lemma unpack_pair ka i u l r :
 input ka i u l r = lin3w_wipe.CHr l
  ([2;u]++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))) [Tp] r.
Proof.
 unfold input. destruct (lin3e78_old.chk ka i) as [n W].
 destruct (lin3e78_old.chk ka (S i)) as [m Y].
 cbn [resN packetK fst snd].
 rewrite <- (pass_chunk l m _ Y eq_refl),<- (pass_chunk _ n _ W eq_refl).
 rewrite !lin3d27_death.CHr_ls. unfold packetK. rewrite !app_assoc. reflexivity.
Qed.
Lemma arrival_width ka i u c X n :
 (forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r) ->
 n+cl K1 [0] X+gap4 ka i u c+3=u+pair_width ka i.
Proof.
 intro A.
 set (K:=[2;u]++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))).
 set (B:=tc t1++[S0]^^(gap4 ka i u c)++mk6).
 assert (R:forall l r,
  lf C (lsL K) ([S1;S0]++rsL [Tp]++[]) l r -[tm]->*
  lf C ([S0;S0]++[S1]^^n) ([S1;S0]++rsL (regP [0] X)++B) l r).
 { intros l r. rewrite <-CHr_lf,<-cfgR_lf. unfold K,B.
   rewrite <-unpack_pair,!Str_app_assoc. apply progress_evstep. exact (A l r). }
 apply width_cons in R. unfold K,B in R.
 rewrite lsL_len,!lsLen_app,!length_app,!len_p1,!rsL_len in R.
 change (rl [Tp]) with 1 in R. change (length mk6) with 6 in R.
 change (cl K1 [0] X) with (rl (regP [0] X)+length (tc t1)).
 unfold pair_width. cbn [lsLen length] in R. lia.
Qed.
