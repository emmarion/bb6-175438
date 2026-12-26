From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e214_end lin3e230_cost lin3e227_upper lin3e38_sz lin3e42_fast lin3e34_tr lin3e20_zone lin3e257_div lin3e288_reserve.
Import ListNotations.
From L3 Require Import lin3e297_threshold lin3e346_save lin3e348_mod.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma child_fee P gf :
 RegA P -> Z.of_nat P mod 4=0 -> thirdGap P gf mod 4=Z.of_N gf mod 4.
Proof.
 intros R H. unfold thirdGap. pose proof (ccUf_eq P R). unfold ccUf in *. lia.
Qed.
Lemma save_mod P G a b :
 RegA P -> Z.of_nat P mod 4=0 -> rich P G ->
 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 thirdGap P (save P G a b) mod 4=Z.of_N G mod 4.
Proof.
 intros R M T A B Y.
 pose proof (cost_merge P b R Y) as H.
 pose proof (merge_floor P b R B) as U.
 destruct (costs_positive P (proj1 R)) as [K J].
 rewrite p4plus in U. unfold rich in T.
 pose proof (fees_mod P b R M) as F.
 assert (Z0:0<=MRof P b) by (clear - U;nia).
 assert (C:KR P+tollL P+8+MRof P b<=Z.of_N G) by (clear - T H;nia).
 assert (E:Z.of_N (save P G a b)=Z.of_N G+4*a-(KR P+tollL P+8+MRof P b)).
 { rewrite <- (save_value _ _ _ _ _ K J Z0 A C). unfold save,hold,gz,MRof. cbv zeta.
   f_equal. f_equal. ring. }
 rewrite child_fee by assumption. clear - F E. lia.
Qed.
Lemma offer_mod P G a b x g u :
 RegA P -> Z.of_nat P mod 4=0 -> RegSz (Pnx P) -> rich P G ->
 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 u=thirdGap P (save P G a b)-bill P x g/15 ->
 (u-tollL (Pnx P)) mod 4=Z.of_N G mod 4.
Proof.
 intros R M S0 T A B Y E.
 pose proof (save_mod _ _ _ _ R M T A B Y) as F.
 pose proof (bill_four P x g R).
 assert (N:tollL (Pnx P) mod 4=0).
 { unfold tollL. rewrite (UK_R _ S0). unfold Pnx. lia. }
 lia.
Qed.
