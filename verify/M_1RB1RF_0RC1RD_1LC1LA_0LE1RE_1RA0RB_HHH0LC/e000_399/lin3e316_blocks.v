From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e11_inv lin3e30_carry lin3e257_gate lin3e315_prefix lin3e315_cut lin3e315_run.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_cross lin3e227_upper lin3e316_place lin3e32_lv2 lin3e259_trail lin3e259_shape lin3e257_budget lin3e257_forget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition front_row d r j : lst :=
 (map (outR d r) (seq 0 j),(6*lin3e0_fastphi.LpF (dP d))%N,
  Some (Z.to_N (outR d r j-tollL (dP d))),None).
Definition old_tail d r (v:fields) j : lst :=
 let '(n,G,a,b):=v in (map (trailAt d r) (seq j (n-j)),G,a,b).
Theorem writes_exact d st r j :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 j<=length (rsOf st) -> written d r st j=map (outR d r) (seq 0 j).
Proof.
 intros L A F. induction j as [|j IH];intros J;[reflexivity|].
 assert (B:j<=length (rsOf st)) by lia.
 pose proof (proj1 (prefix_exit d st r j L A F B)) as E.
 rewrite seq_S,map_app. cbn [map Nat.add]. rewrite <-(IH B),<-E.
 unfold written,prefix_gaps,gapsOf.
 rewrite (first_more _ _ J),!map_app. cbn [map].
 rewrite lin3e11_inv.trR_snoc. apply trR_split.
Qed.
Theorem two_blocks d st r j :
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> j<=length (rsOf st) ->
 replacement d r st j=front_row d r j /\
 remaining st j=old_tail d r (brief st) j.
Proof.
 intros L A F J. split.
 - unfold replacement,front_row. rewrite writes_exact by assumption. reflexivity.
 - pose proof (one_exact d r st L A F) as E. rewrite <-E at 1.
   rewrite <-marker_brief in J.
   destruct (brief st) as [[[n G] a] b]. cbn [markers] in J.
   cbn [rebuildOne remaining old_tail].
   replace n with (j+(n-j)) at 1 by lia. rewrite seq_app,map_app,skipn_app.
   rewrite length_map,length_seq,Nat.sub_diag,skipn_all2 by (rewrite length_map,length_seq;lia).
   reflexivity.
Qed.
Theorem prefix_action d st r j :
 LvD d -> wide d -> InvLd d st -> Firstd d r (rsOf st) ->
 j<=length (rsOf st) -> place_guard d r j ->
 forall X, AscV (dP d) X r (incoming_zone d st j) (Z.to_N X)
     [lvOf (dP d) (front_row d r j)].
Proof.
 intros L W A F J T. rewrite <- (proj1 (two_blocks _ _ _ _ L A F J)).
 exact (proj2 (proj2 (partial_place d st r j L W A F J T))).
Qed.
