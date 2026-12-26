From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3d27_death lin3d31_death lin3e16_res lin3e78_old lin3b1_jump lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e106_width lin3e107_cons lin3e356_width lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
