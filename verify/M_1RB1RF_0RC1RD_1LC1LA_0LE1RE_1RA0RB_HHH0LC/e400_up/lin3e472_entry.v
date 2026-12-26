From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3e91_chain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e25_body lin3e96_ind lin3e123_tg lin3e51_wakef lin3e206_toll lin3e197_guard lin3e197_bounds lin3e197_dash lin3e358_entry lin3e472_return lin3e111_conv lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cover_toll m a gd d :
 credit m+d<=Z.of_N a ->
 Z.of_nat gd=minGap m+(Z.of_N a-thrD m) -> room_after m gd d.
Proof.
 intros A G k K. set (ka:=(S (S m)+2)%nat) in *. set (p:=P0K ka) in *.
 pose proof (toll_ceiling _ _ (enabled ka 0 k ltac:(unfold ka;lia) ltac:(lia) K)) as T.
 pose proof (proj1 (range0 m)) as E. unfold credit in A. fold ka p in A. fold p in T.
 change (0<=minGap m) in E. lia.
Qed.
Lemma frozen_entry m a q d : Nat.odd m=true -> 0<=d -> credit m+d<=Z.of_N a ->
 exists gd, return_from m q a -[tm]->+
 DthAt (S m) (Fb1R (S m)) false gd (frozen_tail q) /\
 Z.of_nat gd=minGap m+(Z.of_N a-thrD m) /\ room_after m gd d.
Proof.
 intros O D A. assert (H:Nat.even m=false) by (unfold Nat.odd in O;now apply negb_true_iff).
 assert (J:thrD m<=Z.of_N a).
 { unfold credit in A. pose proof (p4_pos (S (wide (P0K (S (S m)+2))))). lia. }
 set (X:=[S1] *> rs (T1::fzr (q-1)) ([S1] *> 0inf)).
 assert (F:lin3e25_body.Fin X).
 { unfold X. apply lin3e25_body.Fin_app. rewrite rs_flat. apply lin3e25_body.Fin_app.
   apply (lin3e25_body.Fin_app [S1]). exact (lin3e25_body.Fin_den []). }
 destruct (pinch_death_o m _ 0 X J F O) as (gd & E & R).
 pose proof (eq_trans E (regular_gap m _ J)) as G.
 exists gd. split;[|exact (conj G (cover_toll m a gd d A G))].
 rewrite DthAt_Or by exact (evS_t m H). exact R.
Qed.
Lemma spare q : (64<=q)%nat -> p4 (q-16)=4*p4 (q-17).
Proof. intro H. replace (q-16)%nat with (S (q-17)) by lia. apply p4S'. Qed.
Theorem end_to_entry m q c r s W G n :
 Nat.odd m=true -> (64<=q)%nat -> 1<=c -> credit m+12*Z.of_nat q+12<=p4 (q-17) ->
 fitsT s ((K1,0%nat,q,r),c) -> Rep s W G ->
 c0 -[tm]->+ cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> 0inf) ->
 exists gd, c0 -[tm]->+ DthAt (S m) (Fb1R (S m)) false gd (frozen_tail q) /\
 room_after m gd (3*p4 (q-17)).
Proof.
 intros O Q C Cost F R Run.
 destruct (bare_fit _ _ _ _ _ Q C F) as (I & -> & H & P).
 destruct (freeze_return m q I W G n Q H R) as (a & Eq & T).
 rewrite (spare _ Q) in P. pose proof (p4_pos (q-17)).
 destruct (frozen_entry m a q (3*p4 (q-17)) O ltac:(lia) ltac:(lia)) as (gd & U & E & Room).
 exists gd. split;[|exact Room]. exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run T) U).
Qed.
