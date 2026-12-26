From L3 Require lin3e221_loop lin3e227_upper lin3e230_cost lin3e236_deposit lin3e238_cross lin3e241_size lin3e243_affine lin3e243_range lin3e244_cap lin3e244_loop lin3e244_move lin3e245_fund lin3e245_last lin3e245_price lin3e245_test lin3e245_window lin3e34_tr lin3e38_up lin3e42_fast lin3e93_sweep lin3e9_inv lin3e9_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_upper lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e241_size lin3e42_fast lin3e221_loop lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e244_loop lin3e245_window lin3e245_last lin3e245_test lin3e230_cost lin3e245_price lin3e245_fund lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loaded3 ka rs a y : lst :=
 let P:=front3 ka in let G:=N.of_nat (y-2) in
 (rs,topSix ka,Some (Z.to_N (gz G+4*a-KR P-tollL P)),None).
Local Opaque front3 KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi newLv topSix lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Lemma loaded_funds n rs y a b c :
 let ka:=level n in let st:=loaded3 ka rs a y in
 p4 (odd4 n)<=Z.of_nat y -> 0<=a -> bounded3 ka (frontLast ka b st) ->
 funded3 ka y (advance3 ka c (advance3 ka b st)).
Proof.
 intros ka st Y A X.
 destruct (cost_child (front3 ka) (regA_PL ka 2 ltac:(unfold ka,level;lia))) as (D0 & D1 & _).
 exact (conj D0 (conj D1 (frozen3_room n y a (frontLast ka b st) Y A X))).
Qed.
Theorem loaded_guards n rs r h u a y k :
 let ka:=level n in let st:=loaded3 ka rs a y in let q:=twoZones ka r u st in
 let d:=shift3 ka (2+u) r in
 (3+length rs+u<=h)%nat -> series3 ka r h -> lifts3 ka k -> 0<=a ->
 p4 (odd4 n)<=Z.of_nat y ->
 aligned3 ka (shift3 ka u r) st ->
 passes3 ka k d q /\ funded3 ka y q.
Proof.
 intros ka st q d L F W A Y U.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 set (b:=shift3 ka u r) in *. set (c:=shift3 ka (S u) r).
 set (s:=advance3 ka b st).
 assert (D:length (rsOf st)=length rs) by reflexivity.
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
 - refine (two_price3 ka k b c d st K W I X Z0 R _).
   exact (Z.le_trans _ _ _
     (rising3 ka b c st s K U B V C eq_refl (or_introl Len))
     (rising3 ka c d s q K V C M E eq_refl (or_intror (eq_trans T (f_equal S (eq_sym Len)))))).
 - exact (loaded_funds n rs y a b c Y A X).
Qed.
