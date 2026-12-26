From L3 Require lin3e41_fin lin3e437_six lin3e554_source lin3e565_tail lin3e566_law lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e682_cash lin3e682_front lin3e682_lift lin3e682_model lin3e682_site lin3e764_clock lin3e764_map.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_fin lin3e554_source lin3e566_law lin3e653_find lin3e437_six lin3e565_tail lin3e584_plan lin3e584_row lin3e653_start lin3e682_cash lin3e682_site lin3e682_lift lin3e682_front.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3e653_site lin3e682_model.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e764_map.
Local Open Scope nat_scope.
Local Opaque profile amount firstCash horizonX dueAge.
Section Depth.
Variable z:nat.
Lemma first_point k r u :
 pointZ z k 1 r u=readingZ z (Site 1 (secondD k) r u).
Proof. reflexivity. Qed.
Lemma second_point k r u :
 pointZ z k 2 r u=readingZ z (Site 2 (d4K k 0 0 0) r u).
Proof. reflexivity. Qed.
Lemma first_cash k : 7<=k -> liftZ z k 1 (initialUpper k)=thirdValue k 0.
Proof. apply third_cash. Qed.
Lemma base_cash k : liftZ z k 2 (thirdValue k 0)=amount k 0.
Proof. apply fourth_cash. Qed.
Lemma one_cash k : liftZ z k 3 (amount k 0)=amount k 1.
Proof. apply fifth_cash. Qed.
Lemma advanceZ k i r b u s :
 chooseZ z k (S b) i r (thirdLength u) (readingZ z s)=
 let y:=dueAge k i r (thirdLength u) in
 chooseZ z k b (S i) (liftZ z k i r) ((y-phaseZ z i-4)/4)
 (if y <? thirdLength u then pointZ z k i r y else readingZ z s).
Proof. reflexivity. Qed.
Lemma third_outZ k b :
 chooseZ z k (S b) 2 (thirdValue k 0) (thirdLength (horizonX k))
   (readingZ z (Site 1 (secondD k) (initialUpper k) (horizonX k))) =
 chooseZ z k b 3 (amount k 0) (thirdLength (horizonY k)) (readingZ z (lowerSite k)).
Proof.
 rewrite advanceZ. cbv zeta. rewrite age_third,base_cash. fold (horizonY k).
 rewrite second_point. unfold lowerSite,update. cbv zeta.
 replace ((horizonY k-phaseZ z 2-4)/4) with (thirdLength (horizonY k))
   by (unfold thirdLength;change (phaseZ z 2) with 5;f_equal;lia).
 destruct (horizonY k <? thirdLength (horizonX k));reflexivity.
Qed.
Lemma fourth_outZ k b :
 chooseZ z k (S b) 3 (amount k 0) (thirdLength (horizonY k)) (readingZ z (lowerSite k)) =
 chooseZ z k b 4 (amount k 1) (thirdLength (fourthAge k)) (readingZ z (fourthSite k)).
Proof.
 rewrite advanceZ. cbv zeta. rewrite (age_above k 0),one_cash. fold (fourthAge k).
 rewrite (point_row z k 0). unfold fourthSite,update.
 replace ((fourthAge k-phaseZ z 3-4)/4) with (thirdLength (fourthAge k))
   by (unfold thirdLength;change (phaseZ z 3) with 5;f_equal;lia).
 destruct (fourthAge k <? thirdLength (horizonY k));reflexivity.
Qed.
Theorem cutoff_frontZ k : 7<=k ->
 cutoffZ k z=chooseZ z k (k-7) 4 (amount k 1) (thirdLength (fourthAge k)) (readingZ z (fourthSite k)).
Proof.
 intro K. unfold cutoffZ. cbv zeta. rewrite at_first,seed_cash,first_cash,first_point by exact K.
 change (2+(k-7)) with (S (S (k-7))). fold (thirdLength (horizonX k)).
 rewrite third_outZ. apply fourth_outZ.
Qed.
Local Transparent amount profile.
Lemma ordinary_lift k i : i<z ->
 liftZ z k (4+i) (amount k (S i))=amount k (S (S i)).
Proof. intro H. rewrite plain_lift by lia. reflexivity. Qed.
Local Opaque profile amount limitAt.
Theorem choose_regular k i b : i<=z ->
 chooseZ z k (i+b) 4 (amount k 1) (thirdLength (fourthAge k)) (readingZ z (fourthSite k))=
 let '(m,s):=ordinary k i in chooseZ z k b (4+i) (amount k (S i)) m (readingZ z s).
Proof.
 induction i as [|i IH] in b |- *;intro L;[reflexivity|].
 replace (S i+b) with (i+S b) by lia. rewrite IH by lia.
 cbn [ordinary]. destruct (ordinary k i) as [m s]. cbn [chooseZ].
 replace (4+i) with (3+S i) by lia. rewrite age_above,point_row.
 replace (3+S i) with (4+i) by lia.
 rewrite ordinary_lift by lia.
 assert (F:phaseZ z (4+i)=5) by (unfold phaseZ;rewrite (proj2 (Nat.eqb_neq (4+i) (4+z)) ltac:(lia));reflexivity).
 rewrite F. set (u:=limitAt (profile k (S i)) (amount k (S i)) m).
 replace ((u-5-4)/4) with (thirdLength u) by (unfold thirdLength;f_equal;lia).
 rewrite Nat.add_succ_r. unfold update. destruct (u <? m);reflexivity.
Qed.
End Depth.
