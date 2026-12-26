From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3e91_chain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e25_body lin3e96_ind lin3e51_wakef lin3e206_toll lin3e197_guard lin3e197_dash lin3e358_entry lin3e472_return lin3e111_conv lin3e472_entry.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma frozen_both m a q d : 0<=d -> credit m+d<=Z.of_N a ->
 exists gd, return_from m q a -[tm]->+
 DthAt (S m) (Fb1R (S m)) false gd (frozen_tail q) /\
 Z.of_nat gd=minGap m+(Z.of_N a-thrD m) /\ room_after m gd d.
Proof.
 intros D A. destruct (Nat.odd m) eqn:O;[exact (frozen_entry m a q d O D A)|].
 assert (H:Nat.even m=true) by (unfold Nat.odd in O;now apply negb_false_iff).
 assert (J:thrD m<=Z.of_N a).
 { unfold credit in A. pose proof (p4_pos (S (wide (P0K (S (S m)+2))))). lia. }
 set (X:=[S1] *> rs (T1::fzr (q-1)) ([S1] *> 0inf)).
 assert (F:lin3e25_body.Fin X).
 { unfold X. apply lin3e25_body.Fin_app. rewrite rs_flat. apply lin3e25_body.Fin_app.
   apply (lin3e25_body.Fin_app [S1]). exact (lin3e25_body.Fin_den []). }
 destruct (pinch_death_e m _ 0 X J F H) as (gd & E & R).
 pose proof (eq_trans E (regular_gap m _ J)) as G.
 exists gd. split;[|exact (conj G (cover_toll m a gd d A G))].
 rewrite DthAt_Er by exact (evS_f m H). exact R.
Qed.
