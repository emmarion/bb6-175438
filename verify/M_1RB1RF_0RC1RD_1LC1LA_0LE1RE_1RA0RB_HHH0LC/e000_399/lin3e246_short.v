From L3 Require lin3e221_loop lin3e230_cost lin3e230_tight lin3e236_deposit lin3e238_guard lin3e239_band lin3e241_size lin3e243_affine lin3e243_place lin3e243_range lin3e244_cap lin3e244_loop lin3e244_move lin3e245_fire lin3e245_last lin3e246_frozen lin3e246_narrow lin3e34_tr lin3e38_up lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e236_deposit lin3e238_guard lin3e239_band lin3e241_size lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e230_cost lin3e230_tight lin3e245_fire lin3e245_last lin3e243_affine lin3e243_place lin3e243_range lin3e244_cap lin3e244_move lin3e244_loop lin3e246_frozen lin3e246_narrow lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition short4 ka (st:lst) :=
 match st with (_,_,_,Some gf) => 2*thirdGap (front3 ka) gf<p4 (fourthSize ka)
 | _ => False end.
Local Opaque front3 lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi newLv lin3e238_cross.topSix thirdGap.
Lemma low_funds n y a b c :
 let ka:=level n in let st:=post3 ka a y in
 Z.of_nat y<=10*p4 (odd4 n) -> allows3 ka a -> bounded3 ka (frontLast ka b st) ->
 short4 ka (advance3 ka c (advance3 ka b st)).
Proof.
 intros ka st Y F (_ & X & _).
 pose proof (frozen_upper3 ka y a _ ltac:(unfold ka,level;lia) (proj2 (allows_range _ _ F)) X) as H.
 pose proof (separate4 n) as T. cbv zeta in H,T. fold ka in T.
 change (2*thirdGap (front3 ka) (frozen (front3 ka) y a (frontLast ka b st))<p4 (fourthSize ka)).
 clear - H T Y. lia.
Qed.
Theorem short_guards n r h u a y :
 let ka:=level n in let st:=post3 ka a y in let q:=twoZones ka r u st in
 let d:=shift3 ka (2+u) r in
 (4+u<=h)%nat -> series3 ka r h -> allows3 ka a ->
 Z.of_nat y<=10*p4 (odd4 n) ->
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
 - exact (low_funds n y a b c Y A X).
Qed.
