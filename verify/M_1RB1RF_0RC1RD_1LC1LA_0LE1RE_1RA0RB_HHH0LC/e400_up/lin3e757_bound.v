From L3 Require lin3b2_rle lin3e107_cfold lin3e136_foldv lin3e213_train lin3e216_room lin3e221_loop lin3e246_mass lin3e38_lvk lin3e476_step lin3e584_plan lin3e608_fold lin3e618_gap lin3e618_low lin3e618_range lin3e618_room lin3e681_map lin3e684_advance lin3e687_gate lin3e687_range lin3e687_row lin3e690_price lin3e727_six lin3e740_end lin3e740_finish lin3e740_train lin3e756_wide lin3e93_sweep lin3e98_frz0.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e584_plan lin3e687_row lin3e221_loop lin3e476_step lin3e687_range lin3e690_price lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv altitude p4 lin3e605_dispatch.inRange lin3e686_select.startDepth lin3e643_bridge.at_frame lin3e689_law.occupiedAt lin3e694_law.driveReturn.
From L3 Require Import lin3e136_foldv lin3e608_fold lin3e681_map lin3e684_advance lin3e740_train lin3e740_finish lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e626_kind.suffix trainRoom endSize afterSweep lin3e681_scale.leafAt.
From L3 Require Import lin3e98_frz0 lin3e38_lvk lin3e107_cfold lin3e213_train lin3e216_room lin3e246_mass lin3e618_low lin3e618_room lin3e618_gap lin3e687_gate lin3e740_end lin3e727_six lin3e756_wide lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque dbAt.
Definition span s W G a := a+clS s W+N.to_nat G.
Definition measuredRear e m P q b R c :=
 exists s W G a,funding 16 false P q b s /\ Rep s W G /\
 c=counted m s W G a (den R) /\ (Z.of_nat (span s W G a)<=p4 (e-5))%Z.
Lemma paid_length P e a L :
 P+8<=e -> (Z.of_nat a<=p4 (e-5))%Z -> (Z.of_nat L<=17*p4 P)%Z ->
 (Z.of_nat (a+L)<=p4 (e-4))%Z.
Proof.
 intros E A B.
 pose proof (compare_p4 (S (S (S P))) (e-5) ltac:(lia)) as X.
 rewrite !fourS in X. replace (e-4) with (S (e-5)) by lia. rewrite fourS. lia.
Qed.
Lemma marker_length P q p :
 trainRoom P q p -> (Z.of_nat (ilenV (finalItems P p))<=17*p4 P)%Z.
Proof.
 intros (L & D & _).
 change (Z.of_nat (trainMass (S (S p))+(15+N.to_nat (N.of_nat (finishPay P)))+0)<=17*p4 P)%Z.
 unfold finishPay. pose proof (mass_formula (S (S p))).
 pose proof (compare_p4 (S (S p)) P ltac:(lia)).
 pose proof (p4_lin P ltac:(lia)) as J. rewrite <-p4_eq in J. lia.
Qed.
Lemma word_length P q p :
 trainRoom P q p ->
 (Z.of_nat (List.length (fzBL (S p) (Nfz (S p)))+finishPay P)<=17*p4 P)%Z.
Proof.
 intros (L & D & _). pose proof (frozen_cells (S p) ltac:(lia)).
 pose proof (compare_p4 (S p) P ltac:(lia)). unfold finishPay. lia.
Qed.
Definition ceiling m z t u P :=
 let k:=level m in let e:=altitude k (S z) in
 z+7<=k /\ dbAt k z+3<=reserve_at t u /\ u+5<=e /\ P+8<=e.
Theorem span_renew m z t u P T I dst :
 let e:=altitude (level m) (S z) in
 ceiling m z t u P -> (Z.of_nat T<=p4 (e-4))%Z -> (I<=p4 (S u))%Z ->
 afterSweep m t u T I dst ->
 Wide m t u (outGap m t u T I) (outDigit t T I) z (if z =? 0 then Outer else Inner) dst.
Proof.
 intros e (K & H & U & _) A B (E & Inv & _).
 pose proof (change_cap t u). pose proof (contact_increases (level m) z).
 pose proof (small_offset m u (contact_floor m t u ltac:(lia))).
 pose proof (total_room u e T U A).
 assert (F:fitsDepth (level m) z t u (outGap m t u T I)).
 { split;[exact H|]. split.
   - unfold lin3e618_range.sizeLimit. fold e. destruct t;lia.
   - rewrite E. unfold entryGap. fold e. lia. }
 pose proof (proj1 (bracket _ _ _ _ _) F) as R.
 split;[exact Inv|]. destruct (Nat.eqb_spec z 0);cbn [band];split;try lia;exact (conj K R).
Qed.
