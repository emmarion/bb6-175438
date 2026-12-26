From L3 Require lin3e565_tail lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e682_cash lin3e682_front lin3e682_site lin3e764_clock lin3e764_init lin3e764_map lin3e784_model.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e653_find lin3e565_tail lin3e584_plan lin3e584_row lin3e653_start lin3e682_cash lin3e682_site lin3e682_front.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e764_map lin3e764_init.
Local Open Scope nat_scope.
Local Opaque profile amount lin3e682_model.firstCash horizonX lin3e682_model.dueAge.
From L3 Require Import lin3e784_model.
Local Open Scope nat_scope.
Local Opaque lin3e634_seed.next_input lin3e781_fields.prior limitAt.
Lemma plain_front k z : 7<=k ->
 cutoffE k z=plainRows z k z 4 (amount k 1) (thirdLength (fourthAge k)) (readingZ z (fourthSite k)).
Proof.
 intro K. unfold cutoffE. cbv zeta. rewrite at_first,seed_cash,first_cash,first_point by exact K.
 change (2+z) with (S (S z)). fold (thirdLength (horizonX k)).
 cbn [plainRows]. rewrite age_third,base_cash,second_point. fold (horizonY k).
 fold (thirdLength (horizonY k)). rewrite (age_above k 0),one_cash. fold (fourthAge k).
 fold (thirdLength (fourthAge k)). rewrite (point_row z k 0).
 unfold fourthSite,lowerSite,update. cbv zeta.
 destruct (fourthAge k <? thirdLength (horizonY k)),
   (horizonY k <? thirdLength (horizonX k));reflexivity.
Qed.
Lemma plain_progress k z i b : i<=z ->
 plainRows z k (i+b) 4 (amount k 1) (thirdLength (fourthAge k)) (readingZ z (fourthSite k))=
 let '(m,s):=ordinary k i in plainRows z k b (4+i) (amount k (S i)) m (readingZ z s).
Proof.
 induction i as [|i IH] in b |- *;intro L;[reflexivity|].
 replace (S i+b) with (i+S b) by lia. rewrite IH by lia.
 cbn [ordinary]. destruct (ordinary k i) as [m s]. cbn [plainRows].
 replace (4+i) with (3+S i) by lia. rewrite age_above,point_row.
 replace (3+S i) with (4+i) by lia. rewrite ordinary_lift by lia.
 set (u:=limitAt (profile k (S i)) (amount k (S i)) m).
 rewrite Nat.add_succ_r. unfold update. destruct (u <? m);reflexivity.
Qed.
