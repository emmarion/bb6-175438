From L3 Require lin3e437_six lin3e554_source lin3e565_tail lin3e566_law lin3e584_plan lin3e653_site lin3e653_start lin3e682_cash lin3e682_lift lin3e682_model lin3e682_site.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e554_source lin3e566_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e682_model lin3e437_six lin3e565_tail lin3e584_plan lin3e653_start lin3e653_site.
Local Open Scope nat_scope.
Local Opaque initialUpper thirdValue amount lin3e584_row.profile lin3e634_seed.next_input secondD lin3e653_find.limitAt lin3e653_find.lostAt.
From L3 Require Import lin3e682_cash lin3e682_site lin3e682_lift.
Local Open Scope nat_scope.
Local Opaque liftCash dueAge point readingSite firstCash horizonX horizonY fourthAge.
Local Transparent horizonX horizonY fourthAge.
Lemma at_first k : 7<=k ->
 dueAge k 1 (firstCash k) (allowance1 k)=horizonX k.
Proof. intro K. rewrite seed_cash,initial_time,age_initial by exact K. reflexivity. Qed.
Lemma advance k i r b u s :
 choose k (S b) i r (thirdLength u) (readingSite s)=
 let y:=dueAge k i r (thirdLength u) in
 choose k b (S i) (liftCash k i r) ((y-phase i-4)/4)
 (if y <? thirdLength u then point k i r y else readingSite s).
Proof. reflexivity. Qed.
Lemma third_out k b :
 choose k (S b) 2 (thirdValue k 0) (thirdLength (horizonX k))
   (readingSite (Site 1 (secondD k) (initialUpper k) (horizonX k))) =
 choose k b 3 (amount k 0) (thirdLength (horizonY k)) (readingSite (lowerSite k)).
Proof.
 rewrite advance. cbv zeta. rewrite age_third,fourth_cash. fold (horizonY k).
 rewrite point_third. unfold lowerSite,update. cbv zeta.
 replace ((horizonY k-phase 2-4)/4) with (thirdLength (horizonY k))
   by (unfold thirdLength;change (phase 2) with 5;f_equal;lia).
 destruct (horizonY k <? thirdLength (horizonX k));reflexivity.
Qed.
Lemma fourth_out k b :
 choose k (S b) 3 (amount k 0) (thirdLength (horizonY k)) (readingSite (lowerSite k)) =
 choose k b 4 (amount k 1) (thirdLength (fourthAge k)) (readingSite (fourthSite k)).
Proof.
 rewrite advance. cbv zeta. rewrite (age_above k 0),fifth_cash. fold (fourthAge k).
 rewrite (point_above k 0). unfold fourthSite,update.
 replace ((fourthAge k-phase 3-4)/4) with (thirdLength (fourthAge k))
   by (unfold thirdLength;change (phase 3) with 5;f_equal;lia).
 destruct (fourthAge k <? thirdLength (horizonY k));reflexivity.
Qed.
Theorem cutoff_front k : 7<=k ->
 cutoff k=choose k (k-7) 4 (amount k 1) (thirdLength (fourthAge k)) (readingSite (fourthSite k)).
Proof.
 intro K. unfold cutoff. cbv zeta. rewrite at_first,seed_cash,third_cash,point_initial by exact K.
 change (2+(k-7)) with (S (S (k-7))). fold (thirdLength (horizonX k)).
 rewrite third_out. apply fourth_out.
Qed.
