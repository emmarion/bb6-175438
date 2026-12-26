From L3 Require lin3e213_train lin3e214_end lin3e216_room lin3e221_loop lin3e227_upper lin3e230_cost lin3e230_tight lin3e236_deposit lin3e238_cross lin3e242_limit lin3e243_affine lin3e243_place lin3e243_range lin3e244_cap lin3e244_loop lin3e244_move lin3e245_fund lin3e245_last lin3e245_price lin3e245_test lin3e245_window lin3e34_tr lin3e368_opening lin3e371_end lin3e375_size lin3e377_date lin3e377_exit lin3e38_up lin3e42_fast lin3e93_sweep lin3e9_inv lin3e9_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e221_loop lin3e38_up lin3e34_tr lin3e216_room lin3e213_train lin3e371_end lin3e368_opening lin3e42_fast lin3e236_deposit lin3e9_unit lin3e375_size lin3e238_cross lin3e242_limit lin3e377_exit lin3e377_date lin3e244_cap lin3e244_move lin3e243_place lin3e243_affine lin3e243_range lin3e214_end lin3e245_window lin3e245_last lin3e245_fund lin3e245_test lin3e245_price lin3e244_loop.
Import ListNotations.
From L3 Require Import lin3e230_cost lin3e230_tight lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma reserve_two n y :
 p4 (shape n)<=Z.of_nat y ->
 let P:=front3 (level n) in 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y.
Proof.
 intros Y P.
 assert (Q:(S (S (S (S (S (S (S (P+P)))))))<=shape n)%nat).
 { pose proof (middle_room n) as (_ & H & _). unfold shape,endSize,finalSize,endHeight,even4,P. destruct (branch n);lia. }
 pose proof (compare_p4 _ _ Q) as H.
 rewrite !fourS,p4plus in H. pose proof (four_pos P). nia.
Qed.
Lemma frozen_two n y a b :
 p4 (shape n)<=Z.of_nat y -> 0<=a -> bounded3 (level n) b ->
 let P:=front3 (level n) in
 Z.of_nat y<=2*thirdGap P (frozen P y a b).
Proof.
 intros Y A (_ & _ & D) P. fold P in D.
 assert (H:RegA P) by exact (regA_PL (level n) 2 ltac:(unfold level;lia)).
 destruct (cost_child _ H) as (_ & _ & C).
 pose proof (cost_merge _ _ H D) as M. unfold MRof in M.
 pose proof (reserve_two _ _ Y) as E. cbv zeta in E. fold P in E.
 unfold thirdGap,frozen,gz. cbv zeta.
 set (g:=Z.of_N (N.of_nat (y-2))-4+4*a-KR P-tollL P).
 pose proof (no_loss g) as G. unfold g in G.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) as J end.
 unfold g in *. lia.
Qed.
Local Opaque front3 KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi newLv topSix.
Lemma priced_two n y a b c :
 let ka:=level n in let st:=post3 ka a y in
 p4 (shape n)<=Z.of_nat y -> 0<=a -> bounded3 ka (frontLast ka b st) ->
 funded3 ka y (advance3 ka c (advance3 ka b st)).
Proof.
 intros ka st Y A X.
 destruct (cost_child (front3 ka) (regA_PL ka 2 ltac:(unfold ka,level;lia))) as (D0 & D1 & _).
 exact (conj D0 (conj D1 (frozen_two n y a (frontLast ka b st) Y A X))).
Qed.
Theorem front_both n r h u a y k :
 let ka:=level n in let st:=post3 ka a y in let q:=twoZones ka r u st in
 let d:=shift3 ka (2+u) r in
 (4+u<=h)%nat -> series3 ka r h -> lifts3 ka k -> 0<=a ->
 p4 (shape n)<=Z.of_nat y ->
 aligned3 ka (shift3 ka u r) st ->
 passes3 ka k d q /\ funded3 ka y q.
Proof.
 intros ka st q d L F W A Y U.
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
 - refine (two_price3 ka k b c d st K W I X Z0 R _).
   exact (Z.le_trans _ _ _
     (rising3 ka b c st s K U B V C eq_refl (or_introl Len))
     (rising3 ka c d s q K V C M E eq_refl (or_intror (eq_trans T (f_equal S (eq_sym Len)))))).
 - exact (priced_two n y a b c Y A X).
Qed.
