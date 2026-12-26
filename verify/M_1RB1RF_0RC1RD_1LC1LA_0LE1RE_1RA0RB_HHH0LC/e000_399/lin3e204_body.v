From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3e17_any.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3d14_kappa lin3e93_sweep lin3d0_closure lin3e197_span lin3e204_digits lin3e90_inv lin3e90_run lin3e90_pair lin3e126_dv.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition postY y r := rs (tl0 (repeat Tp (y-2)++[T1;T0])) r.
Lemma body W x y l n r : 3<=x ->
 resume l (lin3k_phi.stk (1::dg W)) n x y r =
 cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> postY y r).
Proof.
 intro X. unfold resume. rewrite fold_left_app.
 change (lin3w_wipe.cfgr l n
  (lin3w_episodes.fw (lin3k_phi.stk (1::dg W))
   (repeat Tp (x-2)++T1::T0::tl0 (repeat Tp (y-2)++[T1;T0]))) r = cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> postY y r)).
 replace (x-2) with (S (x-3)) by lia.
 erewrite fw_walk by (apply walk_stk; [discriminate|reflexivity]).
 cbn [tl0 repeat app inc_head].
 unfold lin3w_wipe.cfgr,lin3w_wipe.CHr,cfgR,lin3t_round.CHr.
 rewrite rs_app,rs_repP. change (rs (T1 :: T0 :: tl0 (repeat Tp (y - 2) ++ [T1; T0])) r) with (S0 >> (mk6 *> postY y r)). rewrite zeros_snoc'. reflexivity.
Qed.
Definition cap q := 2*q*(1+2*q)+4*(2+2*q).
Lemma capD Y a :
 potD 1 (dg (Y++[a])) <= cap (length Y).
Proof.
 rewrite dg_app. unfold cap.
 assert (E: dg [a]<>[]) by (destruct a;discriminate).
 assert (T: Nat.even (length (dg [a]))=true) by (destruct a;reflexivity).
 pose proof (potD_dgE Y 1 _ E T) as P.
 destruct a;cbn [dg lastP pdig app potD Nat.even length] in *;lia.
Qed.
Lemma stats q W V : length W=S q -> Ew W=(4*V+4)%Z -> (0<V)%Z ->
 Inv (dg W) /\ potD 1 (dg W)<=cap q /\ length (dg W)=2*q+2 /\
 (2*fs (dg W) = 2*p4 (S q)-4-2*V)%Z.
Proof.
 intros L E P. split;[apply AD_dg;lia|]. split.
 - destruct W using rev_ind; [discriminate|]. rewrite length_app in L. cbn [length] in L.
   replace q with (length W) by lia. apply capD.
 - rewrite dg_len',L. split;[lia|]. unfold fs,fin.
   destruct (stD_dg W 0 0) as [_ F]. rewrite L in F. rewrite p4_eq. lia.
Qed.
