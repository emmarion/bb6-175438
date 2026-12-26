From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e136_foldv lin3e20_zone lin3e38_sz lin3e41_tow lin3e42_fast lin3e565_seed lin3e565_tail lin3e566_core lin3e570_block lin3e570_row lin3e608_fold lin3e714_train lin3e725_tag lin3e727_object lin3e729_row lin3e734_move lin3e735_full lin3e735_only lin3e735_train lin3e93_sweep lin3e96_ind lin3e9_unit lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_sz lin3e42_fast lin3e96_ind lin3e608_fold lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e570_block lin3e725_tag lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token rowPrice lin3e271_full.train_cost p4.
From L3 Require Import lin3e727_object lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e653_start.horizonX.
From L3 Require Import lin3e734_move lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e38_sz lin3e729_row lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque vtrain lin3e566_law.thirdValue rowFund lin3e653_start.horizonY thirdLength.
From L3 Require Import lin3e735_train lin3e735_full lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Transparent rowPrice.
From L3 Require Import lin3e735_only lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rowPrice lin3e729_slots.oldSlots scanning.
Definition beyondRow P u q := aloneSize P (q+u/2).
Definition readingNext n b P q T c :=
 exists s W G t,leftover b P q s /\ Rep s W G /\ c=counted n s W G t (den T).
Lemma marker_room d :
 RegA (dP d) -> (4*dM d<=4^Z.of_nat (dP d))%Z -> (dM d<=AP (dP d))%Z.
Proof.
 intros [L _] D. rewrite (AP_R _ L).
 pose proof (A_big _ L). pose proof (L_A _ L). pose proof (n_A _ L). lia.
Qed.
Theorem sweep_lone_row n d r u b q T c :
 let P:=dP d in
 9<=u -> u mod 4=3 -> plainRow d r -> RegA P -> (4*dM d<=4^Z.of_nat P)%Z ->
 (forall i,i<u -> rowFund d r i) ->
 fullRoom b P (q+u/2) -> S (q+u/2)<=limit P -> 64<=q ->
 scanning n b true P q (wrapRow d r u u T) c ->
 exists dst,c -[tm]->* dst /\ readingNext n (b+1) (Pnx P) (beyondRow P u q) T dst.
Proof.
 intros P L D A R M F Room U Q Start.
 pose proof Room as ([B _] & Size & _).
 destruct (scan_unspent n b true d r u q T c B Size Q (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) U) A ltac:(lia)
    (marker_room d R M) (F (u-1) ltac:(lia)) Start) as (mid & Run & s & W & G & t & H & Rep0 & Eq).
 assert (Five:fivePaid d r (localDate (thirdLength u))).
 { intros i I. assert (Z:i<u).
   { pose proof (third_tail u L). pose proof (Nat.div_mod u 4 ltac:(lia)).
     unfold thirdDate,localDate in *. lia. }
   destruct (price_bounds _ _ _ (F i Z)) as [Low High]. fold P in High.
   split;[exact Low|]. split;[fold P;lia|].
   exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)). }
 destruct (count_lone d r u b (q+u/2) s L D (proj1 (proj2 (proj1 (proj1 A))))
   R (proj1 (proj2 A)) Five Room U H) as (a & Good & V).
 destruct (sweep_lawCV _ _ _ (V []) W G Rep0 (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & Rep1 & Path & _).
 unfold counted in Eq. rewrite slots_den in Eq. rewrite Eq in Run.
 eexists. split;[exact (evstep_trans _ _ _ _ Run Path)|].
 exists a,W1,G1,t1. exact (conj Good (conj Rep1 eq_refl)).
Qed.
