From L3 Require lin3e20_zone lin3e27_merge lin3e288_reserve lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e525_tick lin3e550_first lin3e554_source lin3e565_seed lin3e570_block lin3e570_row lin3e573_order lin3e596_link lin3e650_second lin3e653_start lin3e714_train lin3e715_saved lin3e722_cap lin3e722_place lin3e722_price lin3e723_intro lin3e725_tag lin3e729_caller lin3e93_sweep lin3e9_inv lin3e9_unit lin3f26_base lin3f27_link lin3f54_fee lin3h24_two lin3i12_rows lin3i41_prices lin3i42_link lin3i49_form lin3v15_empty lin3v18_second.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e525_tick lin3e570_row lin3e573_order lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e9_inv lin3e437_six lin3e554_source lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e570_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation hold := lin3e288_reserve.hold.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Lemma own_big P b : RegA P -> (0<=b)%Z -> (65*p4 P+4<=Z.of_N (lin3h24_two.ownOf P b))%Z.
Proof.
 intros RA Y0.
 pose proof (lin3e722_cap.og_full P RA) as O. cbv zeta in O.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as Ab.
 unfold lin3h24_two.ownOf. rewrite p4_eq.
 revert Y0 O Ab.
 generalize (lin3e27_merge.OGc (S P) (KR P) true),(4^Z.of_nat P)%Z.
 intros o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
Lemma pair_hold P n (G g:N) y :
 RegA P -> 128<=P -> lin3e722_place.priceA P G -> (65*p4 P+4<=Z.of_N G)%Z -> (0<=y<=AP P)%Z ->
 lin3e723_intro.priceB P g -> lin3e723_intro.residueB P g=3 ->
 lin3i42_link.botOKG P (FE,3) (n,sixGap P,Some (hold P G y),Some g) /\
 lin3i42_link.botG (FE,3) (n,sixGap P,Some (hold P G y),Some g)=(F1,3).
Proof.
 intros RA Big [[G0 G1] Gr] Lo Y Pb Rb.
 pose proof (lin3e714_train.big_price P Big) as B.
 destruct (lin3v15_empty.hold_cap P G y (proj1 RA) ltac:(lia) Y) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res P G y (proj1 RA) ltac:(lia) Y) as Hr.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (conj Pb (conj (proj1 (proj2 RA)) Rb))].
 split;[lia|]. rewrite Hr. exact Gr.
Qed.
Lemma fee_hold P n (G:N) y :
 RegA P -> 128<=P -> lin3e715_saved.taggedGap (Pnx P) G -> (0<=y<=AP P)%Z ->
 lin3i42_link.botOKG P (FE,3) (n,sixGap P,Some (hold P G y),None) /\
 lin3i42_link.botG (FE,3) (n,sixGap P,Some (hold P G y),None)=(FV,3).
Proof.
 intros RA Big [[G0 G1] Gr] Y.
 pose proof (lin3e714_train.big_price P Big) as B.
 pose proof (lin3f54_fee.next_scale P) as S4.
 assert (Lo:(64*p4 P+4<=Z.of_N G)%Z) by lia.
 destruct (lin3v15_empty.hold_cap P G y (proj1 RA) Lo Y) as [_ [H0 H1]].
 pose proof (lin3v15_empty.hold_res P G y (proj1 RA) Lo Y) as Hr.
 split.
 - split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. lia.
 - cbn [lin3i42_link.botG fst snd]. rewrite Hr,Gr. reflexivity.
Qed.
Section Cross.
Variables (d:ldat) (r:Z) (j:nat).
Hypothesis R : RegA (dP d).
Hypothesis D4 : dP d mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
Theorem cross_word y :
 (forall i,1<=i<thirdDate j+2 -> earlyPrice (dP d) (rowPrice d r i)) -> (0<=y<=AP (dP d))%Z ->
 let '(n,G,_,b):=returnFields d r (thirdDate j+2) in
 lin3i42_link.botOKG (dP d) (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b) /\
 lin3i42_link.botG (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b)=(F1,3).
Proof.
 intros Pay Y.
 destruct (lin3i49_form.slot_word d r j R D4 L Pay) as [Ok _].
 rewrite (lin3i49_form.ret_cut d r j 2 ltac:(lia)),(lin3i41_prices.fields_word d r j L) in Ok |- *.
 destruct Ok as (_ & _ & Ga & Pb & _ & Rb).
 assert (Eb:earlyPrice (dP d) (rowPrice d r (S (thirdDate j)))) by (apply Pay;unfold thirdDate;lia).
 assert (Big:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 exact (pair_hold (dP d) _ _ _ y R Big Ga (own_big _ _ R (proj1 Eb)) Y Pb Rb).
Qed.
Theorem cross_none y :
 (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) -> (0<=y<=AP (dP d))%Z ->
 let '(n,G,_,b):=returnFields d r (thirdDate j) in
 lin3i42_link.botOKG (dP d) (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b) /\
 lin3i42_link.botG (FE,3) (S n,sixGap (dP d),Some (hold (dP d) G y),b)=(FV,3).
Proof.
 intros Pay Y.
 destruct (lin3i12_rows.none_bottom d r j R D4 L Pay) as [F T]. rewrite F.
 assert (Big:128<=dP d) by (pose proof (proj1 (proj1 R));lia).
 exact (fee_hold (dP d) _ _ y R Big T Y).
Qed.
End Cross.
Lemma cross_fee k :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 lin3v18_second.crossFields k=
 (let '(n,G,_,b):=returnFields d r x in (S n,sixGap (dP d),Some (hold (dP d) G (rowPrice d r x)),b)).
Proof.
 intros d r x. unfold lin3v18_second.crossFields. cbv zeta. fold d r x.
 destruct (returnFields d r x) as [[[n G] a] b]. unfold lin3e288_reserve.hold,gz.
 reflexivity.
Qed.
Theorem low_slot_word k j :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 7<=k -> x=thirdDate j+2 -> (0<=rowPrice d r x<=AP (dP d))%Z ->
 lin3i42_link.botOKG (dP d) (FE,3) (lin3v18_second.lowSlot k) /\
 lin3i42_link.botG (FE,3) (lin3v18_second.lowSlot k)=(F1,3).
Proof.
 intros d r x K Ex Y.
 assert (Odd:x mod 2=1).
 { rewrite Ex. unfold lin3e565_seed.thirdDate. replace (9+4*j+2) with (1+(2*j+5)*2) by lia.
   rewrite Nat.Div0.mod_add. reflexivity. }
 unfold lin3v18_second.lowSlot. fold x. rewrite (proj2 (Nat.eqb_eq _ _) Odd).
 rewrite cross_fee. cbv zeta. fold d r x. rewrite Ex in Y |- *.
 assert (Pay:forall i,1<=i<thirdDate j+2 -> earlyPrice (dP d) (rowPrice d r i)).
 { intros i I. exact (lin3f26_base.second_early k i K ltac:(lia) ltac:(fold x;lia)). }
 pose proof (cross_word d r j (regA_PL k 2 ltac:(lia)) (proj1 (proj2 (lin3e725_tag.plain_second k K)))
   (lin3e40_w4.lamT_ge 1) _ Pay Y) as H.
 destruct (returnFields d r (thirdDate j+2)) as [[[n G] a] b]. exact H.
Qed.
Theorem low_slot_none k j :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 7<=k -> x=thirdDate j -> (0<=rowPrice d r x<=AP (dP d))%Z ->
 lin3i42_link.botOKG (dP d) (FE,3) (lin3v18_second.lowSlot k) /\
 lin3i42_link.botG (FE,3) (lin3v18_second.lowSlot k)=(FV,3).
Proof.
 intros d r x K Ex Y.
 assert (Odd:x mod 2=1).
 { rewrite Ex. unfold lin3e565_seed.thirdDate. replace (9+4*j) with (1+(2*j+4)*2) by lia.
   rewrite Nat.Div0.mod_add. reflexivity. }
 unfold lin3v18_second.lowSlot. fold x. rewrite (proj2 (Nat.eqb_eq _ _) Odd).
 rewrite cross_fee. cbv zeta. fold d r x. rewrite Ex in Y |- *.
 assert (Pay:forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)).
 { intros i I. exact (lin3f26_base.second_early k i K ltac:(lia) ltac:(fold x;lia)). }
 pose proof (cross_none d r j (regA_PL k 2 ltac:(lia)) (proj1 (proj2 (lin3e725_tag.plain_second k K)))
   (lin3e40_w4.lamT_ge 1) _ Pay Y) as H.
 destruct (returnFields d r (thirdDate j)) as [[[n G] a] b]. exact H.
Qed.
Lemma odd_phase x : 9<=x -> x mod 2=1 -> exists j,x=thirdDate j \/ x=thirdDate j+2.
Proof.
 intros L O. exists ((x-9)/4). unfold lin3e565_seed.thirdDate.
 pose proof (Nat.div_mod_eq (x-9) 4) as E. pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)) as B.
 pose proof (Nat.div_mod_eq x 2) as E2.
 assert (H:(x-9) mod 4=0 \/ (x-9) mod 4=1 \/ (x-9) mod 4=2 \/ (x-9) mod 4=3) by lia.
 destruct H as [H|[H|[H|H]]];rewrite H in E;lia.
Qed.
Lemma price_nonneg k : 7<=k -> (0<=rowPrice (secondD k) (initialUpper k) (horizonX k))%Z.
Proof.
 intro K. pose proof (lin3e653_start.computed_second k K) as X.
 destruct (proj1 (lin3e650_second.second_loss k _ K X)) as (D & Pos & L & _ & _).
 pose proof (proj1 (lin3e570_block.price_bounds _ _ _ (lin3e596_link.regular_paid3 k _ 0 ltac:(lia) X L))) as Nonneg.
 exact (Z.le_trans _ _ _ Nonneg (lin3e573_order.row_order _ _ 0 _ D Pos ltac:(lia))).
Qed.
Theorem low_slot_odd k :
 let x:=horizonX k in
 7<=k -> x mod 2=1 -> lin3v18_second.lowOK k ->
 lin3i42_link.botOKG (dP (secondD k)) (FE,3) (lin3v18_second.lowSlot k) /\
 (lin3i42_link.botG (FE,3) (lin3v18_second.lowSlot k)=(F1,3) \/
  lin3i42_link.botG (FE,3) (lin3v18_second.lowSlot k)=(FV,3)).
Proof.
 intros x K Odd Ok. destruct (Ok Odd) as [Cap _].
 pose proof (price_nonneg k K) as Y0.
 assert (X9:9<=x).
 { pose proof (proj1 (proj2 (lin3e550_first.second_before_root k _ ltac:(lia) (lin3e653_start.computed_second k K)))). fold x in H. lia. }
 destruct (odd_phase x X9 Odd) as (j & [E|E]).
 - destruct (low_slot_none k j K E (conj Y0 Cap)) as [A B]. exact (conj A (or_intror B)).
 - destruct (low_slot_word k j K E (conj Y0 Cap)) as [A B]. exact (conj A (or_introl B)).
Qed.
