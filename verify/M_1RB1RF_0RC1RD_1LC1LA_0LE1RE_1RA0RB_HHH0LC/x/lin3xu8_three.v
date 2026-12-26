From L3 Require lin3e221_loop lin3r_rules lin3e774_choice lin3xu0_state lin3xu0_arrive lin3xe2_rows lin3w54_third lin3e766_base lin3e767_paid lin3f34_rows lin3f27_fold lin3i49_final lin3e766_view lin3e566_law lin3e38_lvl lin3e41_fin lin3e565_seed lin3e565_tail lin3e572_depth lin3e572_real lin3e597_fund lin3e641_early lin3e642_pay lin3e653_start lin3e768_choose lin3e768_test lin3e769_test lin3e772_index lin3e772_test lin3e774_inside lin3e774_paid lin3e774_residue lin3e774_third lin3e774_thirdrow.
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
(* lin3xu8_three (stage lin3xu8, ROWGEN): ROW THREE PASSES WITH ANY RUNS ABOVE IT.  Level a variable; the runs X above row three are a variable.
   train_direct : the price conditions of the train (lin3e774_choice.train_slots) without its band test: only the cap 352/15 tops and the row's own digits.
   third_any    : row three in any state but Carry, the entry at thirdStart with ANY runs X  -> before row two with rowsRuns [rowV k 1 false s3] X.
   third_carry  : row three Carry (unpaid at 0 mod 4, price up to the 352/15 cap, so 4 .. 5.5 tops included), row four paid: the same with rows three and four (row four's deadline raised).
   No margin / rOK / commonT. *)
Lemma train_direct k :
 7<=k -> extra k=true -> lin3e774_choice.thirdTrain k ->
 if needsCarry k then lin3e774_thirdrow.trainPair k else lin3e774_paid.trainSingle k.
Proof.
 intro K. set (x:=horizonX k). set (y:=horizonY k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 intros E Test.
 destruct (lin3e772_test.excess_mark k K E) as [Pos Mod].
 assert (Price:lin3e774_inside.trainPrice (d4K k 0 0 0) (lin3e772_test.excessPrice k)) by
    exact (conj Pos (conj (Test E) (lin3e774_third.third_good k _ ltac:(lia) Mod))).
 unfold extra,missing in E. cbv zeta in E. fold x y in E.
 rewrite !Bool.andb_true_iff,Nat.ltb_lt,Nat.eqb_eq in E. destruct E as [[J Even] _].
 pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as W.
 change (visits_left (S (k-7))<=thirdLength y) in W. pose proof (left_enough (S (k-7))) as L.
 assert (H:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (S (k-7))<=(y-9)/4) in W;lia).
 pose proof (phase_cases y H Even) as C.
 change (if needsCarry k then y=thirdDate (thirdLength y)+3 else y=S (thirdDate (thirdLength y))) in C.
 unfold lin3e774_thirdrow.trainPair,lin3e774_paid.trainSingle. cbv zeta. fold x y.
 cbv beta iota zeta delta [thirdData desc base].
 rewrite (start_regular k x ltac:(lia) X).
 destruct (needsCarry k);exact (conj J (conj C Price)).
Qed.
From L3 Require Import lin3e221_loop lin3r_rules.
Local Open Scope nat_scope.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowV := lin3xu0_state.rowV.
Theorem third_any n X c s3 :
 let k:=level n in 7<=k -> s3<>lin3xu0_state.Carry -> lin3xu0_state.Fact k 1 s3 -> lin3e767_four.thirdStart n X c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (rowsRuns [rowV k 1 false s3] X) dst.
Proof.
 intros k K N F Start. destruct (lin3xu0_arrive.three_same k s3 K N F) as (E & O). rewrite E. unfold lin3e767_four.thirdStart in Start. fold k in Start.
 destruct O as [S3|(Ex & Ok)].
 - assert (Tt:lin3e774_choice.thirdTrain k) by (intros _;unfold lin3e772_test.excessPrice;exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 S3))))))).
   pose proof (train_direct k K (lin3w54_third.extra_even k S3) Tt) as Tr. rewrite (lin3w54_third.carry_even k S3) in Tr.
   destruct (lin3e774_paid.one_train n X c K Tr Start) as (dst & Run & At).
   exists dst. split;[exact Run|]. unfold lin3xe2_rows.row3. rewrite (lin3w54_third.extra_even k S3).
   rewrite <-(lin3f34_rows.paid_third_rows k X (lin3w54_third.even_date k S3)). exact At.
 - destruct (lin3e766_base.third_retry n X c K (proj1 (lin3e768_choose.test_old k) Ex) Start) as (dst & Run & At).
   exists dst. split;[exact Run|]. unfold lin3xe2_rows.row3. rewrite Ex.
   assert (Eq:lin3e766_base.thirdRuns k X=rowsRuns [lin3xe2_rows.rowX (d4K k 0 0 0) (lin3e566_law.thirdValue k 0) (horizonY k) (thirdLength (horizonX k))] X).
   { rewrite <-(lin3xe2_rows.one_runs _ _ _ _ 2 X Ok). unfold lin3e766_base.thirdRuns. rewrite <-(lin3i49_final.third_base k K). reflexivity. }
   change (lin3e729_inner.beforeTwo n (lin3e766_base.thirdRuns k X) dst) in At. rewrite Eq in At. exact At.
Qed.
