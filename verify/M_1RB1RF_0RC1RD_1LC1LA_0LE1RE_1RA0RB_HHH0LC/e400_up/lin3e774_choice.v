From L3 Require lin3e38_lvl lin3e41_fin lin3e565_seed lin3e565_tail lin3e572_depth lin3e572_real lin3e597_fund lin3e641_early lin3e642_pay lin3e653_start lin3e768_choose lin3e768_test lin3e769_test lin3e772_index lin3e772_test lin3e774_inside lin3e774_paid lin3e774_residue lin3e774_third lin3e774_thirdrow.
From Coq Require Import String List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e642_pay lin3e572_real lin3e565_seed lin3e565_tail lin3e641_early lin3e572_depth lin3e41_fin lin3e597_fund lin3e653_start.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e729_inner.beforeTwo.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e767_four.thirdStart.
Local Open Scope nat_scope.
Local Transparent lin3e767_four.thirdStart.
Local Opaque horizonY horizonX lin3e570_row.rowPrice lin3e227_upper.tollL.
From L3 Require Import lin3e768_choose lin3e768_test.
Local Open Scope nat_scope.
Local Transparent lin3e767_four.thirdStart.
From L3 Require Import lin3e774_inside lin3e772_index lin3e769_test lin3e772_test lin3e774_paid lin3e774_thirdrow lin3e774_third lin3e774_residue.
Local Open Scope nat_scope.
Definition thirdTrain k :=
 extra k=true -> (15*chargeAt (PL k 3) (excessPrice k)<=352*scale (PL k 3))%Z.
Lemma train_slots k :
 7<=k -> bandCheck k=false -> thirdTrain k ->
 if needsCarry k then trainPair k else trainSingle k.
Proof.
 intro K. set (x:=horizonX k). set (y:=horizonY k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 intros G Test.
 assert (E:extra k=true).
 { unfold bandCheck in G. cbv zeta in G. destruct (extra k);[reflexivity|discriminate]. }
 destruct (excess_mark k K E) as [Pos Mod].
 assert (Price:trainPrice (d4K k 0 0 0) (excessPrice k)) by
    exact (conj Pos (conj (Test E) (third_good k _ ltac:(lia) Mod))).
 unfold extra,missing in E. cbv zeta in E. fold x y in E.
 rewrite !Bool.andb_true_iff,Nat.ltb_lt,Nat.eqb_eq in E. destruct E as [[J Even] _].
 pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as W.
 change (visits_left (S (k-7))<=thirdLength y) in W. pose proof (left_enough (S (k-7))) as L.
 assert (H:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (S (k-7))<=(y-9)/4) in W;lia).
 pose proof (phase_cases y H Even) as C.
 change (if needsCarry k then y=thirdDate (thirdLength y)+3 else y=S (thirdDate (thirdLength y))) in C.
 unfold trainPair,trainSingle. cbv zeta. fold x y.
 cbv beta iota zeta delta [thirdData desc base].
 rewrite (start_regular k x ltac:(lia) X).
 destruct (needsCarry k);exact (conj J (conj C Price)).
Qed.
