From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e109_gh lin3e111_item lin3e123_chk lin3e123_data lin3e123_tg lin3e327_plan lin3e329_single lin3e330_five lin3e330_generate lin3e331_pack lin3e331_read lin3e331_unit lin3e332_append lin3e332_shape lin3e332_test lin3e35_kap lin3e36_res lin3e92_inv lin3e96_ind lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e36_res lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e330_generate lin3e111_item lin3e123_tg lin3e123_chk lin3e9_inv lin3e109_gh lin3e331_unit lin3e108_l1s lin3e327_plan lin3e123_data lin3e331_read lin3e331_pack lin3e332_append lin3e330_five lin3e329_single lin3e332_test lin3e332_shape lin3e96_ind.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition known5 := first_classes ++ [M 1 31396 31397].
Definition remainder5 w R := trailR [first_gap] (den (start_runs 5 h5 f5 w R) 0inf).
Local Opaque first_classes five_plan lin3e332_fast.quick lin3e332_schedule.send pack kobsb trlO runsL rrOf start_runs.
Lemma rendered5 :
 exists ks,
 pack 5 (lead 5 1953 3 g5) (trlO 5 1739 433 first_gap [] five_plan)
 = Some (ks,[pending5;first_gap]) /\
 kobsb ks first_classes=true /\ gapb pending5 1 31396 31397=true.
Proof.
 pose proof table_ok as H. unfold test5,packed5 in H.
 destruct (pack 5 lead5 walk5) as [[ks gs]|] eqn:E; [|discriminate].
 exists (ks++[packA gs (PK 5) finalA]). split.
 - rewrite five_lead,tail_shape. fold lead5 walk5 finalA pending5.
   exact (pack_last 5 walk5 lead5 ks gs finalA [pending5;first_gap] E).
 - now apply andb_true_iff in H.
Qed.
Lemma attach_marker its a b r :
 itemsV (its++[XM a]) (trailR [b] r) = itemsV its (trailR [a;b] r).
Proof. rewrite itemsV_app. reflexivity. Qed.
Lemma marker_class a : gapb a 1 31396 31397=true ->
 Forall2 inItB [XM a] (map toIt [M 1 31396 31397]).
Proof. intro G. constructor; [exact (gapb_ok _ _ _ _ G)|constructor]. Qed.
Local Opaque start_gap itemsV trailR.
Lemma objects5 w R :
 exists its, rrOf 5 (nnL 2) 3 g5 [] (runs5 w R) = itemsV its (remainder5 w R) /\
 Forall2 inItB its (map toIt known5).
Proof.
 destruct rendered5 as (ks & P & K & G).
 destruct (read_generated 5 1953 3 g5 _ (start_runs 5 h5 f5 w R) _ _ _
   ltac:(lia) ltac:(unfold expOK;change (i0K 5) with 4;lia) P K) as [D F].
 exists (letters ks++[XM pending5]). split.
 - rewrite last_index. unfold remainder5. rewrite attach_marker. unfold runs5,generated. fold first_gap. exact D.
 - unfold known5. rewrite map_app. apply Forall2_app; [exact F|].
   exact (marker_class pending5 G).
Qed.
