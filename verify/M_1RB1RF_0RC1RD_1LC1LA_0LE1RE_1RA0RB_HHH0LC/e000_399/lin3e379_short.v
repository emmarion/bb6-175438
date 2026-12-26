From L3 Require lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e230_cost lin3e230_tight lin3e236_deposit lin3e238_cross lin3e238_guard lin3e239_band lin3e240_guard lin3e243_affine lin3e243_place lin3e243_range lin3e244_cap lin3e244_loop lin3e244_move lin3e245_fire lin3e245_last lin3e246_frozen lin3e246_narrow lin3e246_short lin3e366_join lin3e368_opening lin3e371_drain lin3e371_end lin3e373_return lin3e375_size lin3e377_date lin3e377_exit lin3e377_guard lin3e38_up lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e38_up lin3e20_zone lin3e216_room lin3e213_train lin3e230_cost lin3e373_return lin3e371_drain lin3e371_end lin3e368_opening lin3e366_join lin3e236_deposit lin3e230_tight lin3e375_size lin3e238_guard lin3e238_cross lin3e240_guard lin3e377_exit lin3e377_guard lin3e377_date lin3e244_cap lin3e244_move lin3e243_place lin3e243_affine lin3e243_range lin3e245_fire lin3e245_last lin3e246_narrow lin3e246_short lin3e246_frozen lin3e244_loop lin3e239_band lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma room_both n :
 let ka:=level n in
 2*(10*p4 (shape n)+32*p4 (front3 ka))<p4 (fourthSize ka).
Proof.
 intro ka. unfold shape,middleSize. fold ka.
 pose proof (reentry_scale n) as Scale. unfold middleSize in Scale. fold ka in Scale.
 destruct (branch n).
 - exact (separate4 n).
 - set (e:=endSize false (even4 ka) (jumpSize ka (throughD ka (depthD ka)))).
   assert (J:(S (S (S e))<=fourthSize ka)%nat).
   { unfold scales4 in Scale. unfold e,endSize,endHeight,fourthSize,even4,Pnx in *;lia. }
   assert (R:(S (S (front3 ka))<=e)%nat) by (unfold e,endSize,endHeight,even4;lia).
   pose proof (compare_p4 _ _ J) as L. pose proof (compare_p4 _ _ R) as M.
   rewrite !fourS in L. rewrite !fourS in M. pose proof (four_pos (front3 ka)). lia.
Qed.
Local Opaque front3 lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi newLv topSix thirdGap.
Lemma low_both n y a b c :
 let ka:=level n in let st:=post3 ka a y in
 Z.of_nat y<=10*p4 (shape n) -> allows3 ka a -> bounded3 ka (frontLast ka b st) ->
 short4 ka (advance3 ka c (advance3 ka b st)).
Proof.
 intros ka st Y F (_ & X & _).
 pose proof (frozen_upper3 ka y a _ ltac:(unfold ka,level;lia) (proj2 (allows_range _ _ F)) X) as H.
 pose proof (room_both n) as T. cbv zeta in H,T. fold ka in T.
 change (2*thirdGap (front3 ka) (frozen (front3 ka) y a (frontLast ka b st))<p4 (fourthSize ka)).
 clear - H T Y. lia.
Qed.
Theorem short_both n r h u a y :
 let ka:=level n in let st:=post3 ka a y in let q:=twoZones ka r u st in
 let d:=shift3 ka (2+u) r in
 (4+u<=h)%nat -> series3 ka r h -> allows3 ka a ->
 Z.of_nat y<=10*p4 (shape n) ->
 aligned3 ka (shift3 ka u r) st ->
 narrow3 ka d q /\ short4 ka q.
Proof.
 intros ka st q d L F A Y U.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 set (b:=shift3 ka u r) in *. set (c:=shift3 ka (S u) r).
 set (s:=advance3 ka b st).
 assert (D:length (rsOf st)=1%nat) by reflexivity.
 destruct (two_shapes ka r u st I) as (H & J & Len & _ & T).
 fold b c s in Len,J. fold q in T.
 destruct (next_zone ka r h u st K F ltac:(lia) ltac:(lia) U H) as (V & _).
 fold b s c in V.
 destruct (next_zone ka r h (S u) s K F ltac:(lia) ltac:(lia) V J) as (M & _).
 change (aligned3 ka d q) in M.
 pose proof (series_cap ka r h u (rsOf st) F ltac:(lia)) as B.
 pose proof (series_cap ka r h (S u) (rsOf s) F ltac:(lia)) as C.
 pose proof (series_cap ka r h (2+u) (rsOf q) F ltac:(lia)) as E.
 pose proof (proj1 (front_last ka b st K U B)) as X.
 pose proof (proj1 (front_last ka c s K V C)) as Z0.
 pose proof (proj1 (front_last ka d q K M E)) as R.
 split.
 - exact (tight3 ka b c d st K I X Z0 R).
 - exact (low_both n y a b c Y A X).
Qed.
