From L3 Require lin3e38_lvl lin3e565_seed lin3e565_tail lin3e572_depth lin3e572_real lin3e597_fund lin3e641_early lin3e642_pay lin3e653_start lin3e768_choose lin3e768_test lin3e772_index lin3e772_test lin3e774_choice lin3e774_residue lin3e775_choice lin3e777_child lin3e777_pair.
From Coq Require Import String List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e642_pay lin3e572_real lin3e565_seed lin3e565_tail lin3e641_early lin3e572_depth lin3e597_fund lin3e653_start.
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
From L3 Require Import lin3e772_index lin3e772_test lin3e774_residue lin3e774_choice.
Local Open Scope nat_scope.
Local Opaque chargeAt scale PL.
From L3 Require Import lin3e775_choice lin3e777_child lin3e777_pair.
Local Open Scope nat_scope.
Definition thirdSwitch k :=
 extra k=true -> switchBand (PL k 3) (excessPrice k).
Theorem choose_switch k :
 7<=k -> thirdSwitch k ->
 if takeShort k then switchPhase k else thirdTrain k.
Proof.
 intros K Max. unfold takeShort.
 destruct (extra k) eqn:E;[|intro F;congruence].
 specialize (Max E). cbn [andb].
 destruct (Z.ltb_spec (352*scale (PL k 3)) (15*chargeAt (PL k 3) (excessPrice k))) as [High|Low].
 2:{ intros _. exact Low. }
 set (x:=horizonX k). set (y:=horizonY k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 unfold extra,missing in E. cbv zeta in E. fold x y in E.
 rewrite !Bool.andb_true_iff,Nat.ltb_lt,Nat.eqb_eq,Z.ltb_lt in E. destruct E as [[J Even] Below].
 pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as W.
 change (visits_left (S (k-7))<=thirdLength y) in W. pose proof (left_enough (S (k-7))) as L.
 assert (H:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (S (k-7))<=(y-9)/4) in W;lia).
 pose proof (phase_cases y H Even) as C.
 change (if needsCarry k then y=thirdDate (thirdLength y)+3 else y=S (thirdDate (thirdLength y))) in C.
 unfold switchPhase. cbv zeta. fold x y.
 cbv beta iota zeta delta [thirdData desc base].
 rewrite (start_regular k x ltac:(lia) X).
 exact (conj J (conj C (conj High (conj Max Below)))).
Qed.
