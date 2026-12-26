From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e227_upper lin3e41_fin lin3e41_tow lin3e437_six lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e584_plan lin3e584_row lin3e596_link lin3e597_fund lin3e601_four lin3e617_path lin3e641_early lin3e642_call lin3e642_pay lin3e647_price lin3e650_pair lin3e650_root lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_inner lin3e729_ready lin3e729_row lin3e766_base lin3e768_prior lin3e771_four lin3e771_third lin3e772_four lin3e772_gates lin3e772_hit lin3e772_index lin3e774_inside lin3e774_residue lin3e774_resume lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay lin3e642_call lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner.
Import ListNotations.
From L3 Require Import lin3e617_path.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e766_roll.retryTest lin3e766_view.retryRow lin3e766_view.retryParent.
From L3 Require Import lin3e768_prior lin3e771_four lin3e766_base.
Local Open Scope nat_scope.
Local Opaque fourthRuns extraRuns lin3e771_resume.afterExtra.
From L3 Require Import lin3e772_four lin3e772_hit lin3e772_gates lin3e774_resume lin3e774_inside lin3e772_index lin3e771_third.
Local Open Scope nat_scope.
Definition trainPair k :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 y<thirdLength (horizonX k) /\ y=thirdDate (thirdLength y)+3 /\ trainPrice d (rowPrice d r y).
Lemma train_hit d x :
 trainPrice d x -> hitBand (dP d) x.
Proof.
 intros [P [M _]]. split;[exact P|]. unfold lin3e774_residue.scale,chargeAt in M.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP d)) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem two_train n T c :
 let k:=level n in let x:=horizonX k in let y:=horizonY k in
 7<=k -> trainPair k ->
 callerState n (prefix2 k) (profile k 0) (amount k 0) (fourthRuns k T) (thirdLength y) [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (extraThird k T) dst.
Proof.
 intros k x y K (J & Phase & Band) Start.
 set (R:=fourthRuns k T) in *.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 fold x y in X,Y.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 pose proof (root_limit n x K X) as V.
 pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as W.
 change (visits_left (S (k-7))<=thirdLength y) in W. pose proof (left_enough (S (k-7))).
 assert (Z0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (S (k-7))<=(y-9)/4) in W;lia).
 set (d:=desc (thirdData k 0)). set (r:=base (thirdData k 0)).
 assert (F:forall i,thirdDate (thirdLength y)<=i<y -> rowFund d r i).
 { intros i L. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   pose proof (proj1 (proj2 Y)). exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)). }
 destruct (return_caller n (prefix1 k) d r y (profile k 0) (amount k 0) R [] c Z0 (third_limit n x y K X Y) F Start)
    as (v & z & Path & S0 & Row).
 assert (D:due ([]++[(secondD k,initialUpper k)]) (thirdLength x)) by exact (conj (link_paid _ _ _ A) I).
 assert (Walk:walkingVisits (dP d) (rowIn d r) (thirdLength x) (callerState n (prefix1 k) d r)).
 { refine (walking_clock n ([]++[(secondD k,initialUpper k)]) _ _ _ x K X _ D).
   change (thirdDate (thirdLength x)<=x). exact (proj1 (third_tail x ltac:(lia))). }
 assert (OK:readyRow d r 2 y (thirdLength x)).
 { change (readyRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 y (thirdLength x)).
   rewrite (start_regular k x ltac:(lia) X). exact (ready_third k x y K X Y). }
 assert (Stop:priceStop d r (thirdLength x) y).
 { change (priceStop (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (thirdLength x) y).
   rewrite (start_regular k x ltac:(lia) X). exact (limit_spec _ _ _). }
 fold d r y x in J,Phase,Band.
 assert (Price:(dM d<rowPrice d r y<tollL (dP d))%Z).
 { split.
   - destruct (proj1 (proj2 Stop));[lia|assumption].
   - destruct (OK J) as (V0 & _ & (_ & _ & _ & _ & Cost & _) & _).
     exact (Z.le_lt_trans _ _ _ (proj1 (train_limits _ _ (proj1 (proj2 V0)) Band)) Cost). }
 pose proof (proj1 (proj2 (proj2 (OK J)))) as Rap.
 destruct (margin_gates k x y K X Y J Phase (proj1 Price) (train_hit d _ Band))
   as [Route Room].
 pose proof (fourth_range k T K J Phase Rap (proj1 Price) (proj1 Band)) as Child.
 destruct Row as (Pres & View & Tail). rewrite (phase_three d r y Phase) in View.
 destruct (train_pair _ d r 2 y (thirdLength x) z R v _ _ _ (extraRuns k T) (clock_flexible _ _ _ _) Walk
    J OK Price Band Route Room Tail Child S0 Pres View) as (mid & Run & Out).
 change (callerState n (prefix1 k) d r (extraThird k T) (thirdLength x) [] mid) in Out.
 destruct (return_caller n [] _ _ x d r _ [] mid ltac:(lia) V
    (fun i I=>regular_paid3 k x i ltac:(lia) X (proj2 I)) Out) as (dst & w & Move & End & Fields).
 exists dst. split;[exact (evstep_trans _ _ _ _ Path (evstep_trans _ _ _ _ Run Move))|].
 exists w. exact (conj End Fields).
Qed.
