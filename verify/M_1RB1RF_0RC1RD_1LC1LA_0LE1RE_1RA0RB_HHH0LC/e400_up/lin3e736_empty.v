From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e20_zone lin3e331_unit lin3e41_tow lin3e42_fast lin3e565_seed lin3e565_tail lin3e566_core lin3e570_block lin3e570_row lin3e570_slots lin3e594_prefix lin3e608_fold lin3e714_train lin3e722_price lin3e725_tag lin3e727_object lin3e729_row lin3e729_slots lin3e735_full lin3e735_read lin3e735_train lin3e736_bare lin3e736_join lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e42_fast lin3e96_ind lin3e107_cfold lin3e608_fold lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e725_tag lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token rowPrice lin3e271_full.train_cost p4.
From L3 Require Import lin3e729_slots lin3e727_object lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e653_start.horizonX.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e594_prefix lin3e729_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque vtrain lin3e566_law.thirdValue rowFund lin3e653_start.horizonY thirdLength.
From L3 Require Import lin3e735_train lin3e735_full lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Transparent rowPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rowPrice oldSlots scanning.
From L3 Require Import lin3e735_read lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt p4 readingNext.
From L3 Require Import lin3e736_join lin3e736_bare lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent vtrain.
Theorem empty_row n d r u b q T c :
 let P:=dP d in
 9<=u -> u mod 4=1 -> plainRow d r -> RegA P -> (4*dM d<=4^Z.of_nat P)%Z ->
 (forall i,i<u -> rowFund d r i) ->
 fullRoom b P (q+u/2-1) -> q+u/2<=limit P -> 64<=q ->
 readingNext n b P q (wrapRow d r u u T) c ->
 exists dst,c -[tm]->* dst /\ scanning n (b+1) false (Pnx P) (q+u/2) T dst.
Proof.
 intros P L D A R M F Room U Q Start.
 pose proof Room as ([B _] & Size & _).
 destruct (original_prices _ _ u A ltac:(lia) (marker_room d R M) (F (u-1) ltac:(lia))) as [Len Tags].
 unfold wrapRow in Start. rewrite Nat.sub_diag in Start.
 assert (W:0<u/2) by (pose proof (Nat.div_mod u 2 ltac:(lia));pose proof (Nat.mod_upper_bound u 2 ltac:(lia));lia).
 destruct (bridge_marks n b P q (passGaps d r u (u/2)) (oldSlots d r u T) c B Size Q
   ltac:(rewrite Len;exact U) ltac:(rewrite Len;exact W) Tags Start) as (mid & Run & V).
 rewrite Len,bare_slots in V by (exact (proj1 (proj2 (proj1 (proj1 A))))||assumption).
 destruct V as (s & W0 & G & t & H & Rep0 & Eq).
 assert (Pay:forall i,localDate (thirdLength u)<i<localDate (thirdLength u)+4 ->
   earlyPrice P (rowPrice d r i)).
 { intros i I. assert (Z:i<u).
   { pose proof (third_tail u L). unfold thirdDate,localDate in *. lia. }
   destruct (price_bounds _ _ _ (F i Z)) as [Low High].
   split;[exact Low|]. split;[fold P in M;lia|].
   exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)). }
 pose proof (gap_reserve d r (localDate (thirdLength u)) R (proj1 (proj2 A)) Pay) as Gap.
 destruct (pay_marker _ _ _ _ _ Room Gap H) as (a & E & Good).
 replace (S (q+u/2-1)) with (q+u/2) in Good by lia.
 destruct (vtrainC_ok [keptAt d r (localDate (thirdLength u))] s a ltac:(cbn [vtrain];rewrite E;reflexivity) W0 G Rep0 (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & Rep1 & Path & _).
 rewrite <-lin3e331_unit.markers in Path. unfold counted in Eq. rewrite trailRuns_den in Eq. rewrite Eq in Run.
 eexists. split;[exact (evstep_trans _ _ _ _ Run Path)|].
 exists a,W1,G1,t1. exact (conj Good (conj Rep1 eq_refl)).
Qed.
