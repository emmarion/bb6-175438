From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e550_first lin3e565_seed lin3e565_tail lin3e570_row lin3e573_guard lin3e584_plan lin3e584_row lin3e601_four lin3e641_early lin3e641_seed
 lin3e642_call lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_initial lin3e648_rules lin3e648_wide lin3e645_wide lin3e650_pair lin3e650_root lin3e653_find lin3e653_site lin3e653_start
 lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e763_chain lin3e763_facts lin3e764_clock lin3e764_frame lin3e764_base lin3e765_back lin3e766_base lin3e766_roll lin3e766_view
 lin3e767_four lin3e767_back lin3e617_path lin3e583_block lin3e786_test lin3e772_test lin3e774_inside lin3e774_residue lin3e581_range lin3e570_block lin3r_rules
 lin3xu0_row lin3xu0_walk lin3xu0_state lin3xu0_arrive lin3xe2_rows lin3f27_fold lin3f27_link lin3f34_rows lin3xu8_visit lin3xu8_good lin3xu8_pass lin3xu8_three lin3xu0_arr lin3e774_thirdrow lin3e774_choice lin3e772_test lin3i49_final lin3e729_inner lin3e768_choose lin3e771_third.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e642_pay lin3e642_call lin3e565_seed lin3e644_transfer lin3e647_price lin3e641_seed
 lin3e565_tail lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e650_pair lin3e648_initial lin3e648_rules lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller
 lin3e729_ready lin3e763_chain lin3e763_facts lin3e764_frame lin3e764_clock lin3e653_site lin3e617_path lin3e729_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e766_view lin3e766_roll lin3e765_back.
Local Opaque retryTest retryRow retryParent.
From L3 Require Import lin3e766_base lin3e767_four.
(* lin3xu8_carry (stage lin3xu8, ROWGEN): ROW THREE CARRY (unpaid at 0 mod 4) WITH ANY PRICE UP TO THE TRAIN CAP (so 4 .. 5.5 tops included), row four paid,
   rows five and up quiet OR SPENT.  Level a variable.
   descent_up : rows five .. z+4 passed (quiet or spent), the entry at row four's caller.   four_carry : row four by its retry (paid), row three by lin3e774_thirdrow.two_train
   with the train test of lin3xu8_three.train_direct (no 4-tops cap: lin3xu0's carry_law asked cap4).   carry_chain : the two.
   Mentions no margin / rOK / commonT. *)
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowV := lin3xu0_state.rowV.
Local Notation Fact := lin3xu0_state.Fact.
Local Notation Facts := lin3xu0_state.Facts.
Local Notation isCarry := lin3xu0_state.isCarry.
Theorem descent_up n z us :
 let k:=level n in k=z+7 -> length us=z -> lin3xu8_pass.noCarry us=true -> Facts k 3 us ->
 forall i R c,i<=z -> callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) R (indexAge k i) [] c ->
 exists dst,c -[tm]->* dst /\ callerState n (windowRows k 0) (profile k 1) (amount k 1) (rowsRuns (lin3xu0_state.rowsV k 3 false (firstn i us)) R) (indexAge k 0) [] dst.
Proof.
 intros k Kz Ln N Fs i. induction i as [|i IH];intros R c I Start.
 - exists c. split;[apply evstep_refl|exact Start].
 - pose proof (lin3xu8_pass.facts_nth k us 3 i Fs ltac:(lia)) as F1. pose proof (lin3xu8_pass.nocarry_nth us i N ltac:(lia)) as Nc1.
   set (st:=snd (nth i us (0%Z,lin3xu0_state.Paid))) in *.
   destruct (lin3xu8_pass.pass_up n i R c st ltac:(fold k;lia) ltac:(fold k;lia) Nc1 F1 Start) as (mid & Run & At).
   destruct (IH _ mid ltac:(lia) At) as (dst & Move & Done).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Move)|].
   rewrite (lin3xu8_pass.firstn_snoc us (0%Z,lin3xu0_state.Paid) i ltac:(lia)),lin3xu8_pass.rowsV_snoc by exact (lin3xu8_pass.nocarry_firstn us _ N).
   rewrite lin3f34_rows.rowsRuns_app. rewrite firstn_length,Nat.min_l by lia. exact Done.
Qed.
Theorem four_carry n T c s4 :
 let k:=level n in 7<=k -> Fact k 1 lin3xu0_state.Carry -> lin3xu0_arr.okPaid s4=true -> Fact k 2 s4 ->
 callerState n (windowRows k 0) (profile k 1) (amount k 1) T (indexAge k 0) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (rowsRuns [rowV k 1 false lin3xu0_state.Carry;rowV k 2 true s4] T) dst.
Proof.
 intros k K F3 O4 F4 Start.
 assert (Q:lin3xu0_arrive.quiet s4=true) by (destruct s4;try discriminate O4;reflexivity).
 destruct (lin3xu0_arrive.up_same k 0 s4 Q F4) as (_ & O).
 assert (P4:(lin3e227_upper.tollL (dP (profile k 0))<=rowPrice (profile k 0) (amount k 0) (fourthAge k))%Z) by (destruct s4;try discriminate O4;exact (proj2 F4)).
 destruct (fourth_only n (k-7) T [] c ltac:(fold k;lia) (lin3xe2_rows.one_test _ _ _ _ _ 3 O) Start) as (d1 & Run1 & At1).
 assert (Tt:lin3e774_choice.thirdTrain k).
 { intros _. destruct F3 as (_ & _ & _ & Ch). unfold lin3e772_test.excessPrice,lin3e774_residue.scale. exact Ch. }
 pose proof (lin3xu8_three.train_direct k K (lin3xu0_arrive.c_extra k (k-7) ltac:(lia) F3) Tt) as Tr. rewrite (lin3xu0_arrive.c_carry k F3) in Tr.
 destruct (lin3e774_thirdrow.two_train n T d1 K Tr At1) as (d2 & Run2 & At2).
 assert (Ev:horizonY k mod 2=0) by (exact (proj1 (proj1 F3))).
 assert (Nm:lin3f34_rows.rowNormal (lin3f34_rows.extraFourth k)) by (right;exact P4).
 change (lin3e729_inner.beforeTwo n (lin3e771_third.extraThird k T) d2) in At2. rewrite (lin3f34_rows.extra_third_rows k T Ev Nm) in At2.
 exists d2. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|].
 replace [rowV k 1 false lin3xu0_state.Carry;rowV k 2 true s4] with [lin3f34_rows.extraRow k;lin3f34_rows.extraFourth k];[exact At2|].
 unfold lin3f34_rows.extraRow. cbv zeta. rewrite (lin3i49_final.third_base k K). destruct s4;try discriminate O4;reflexivity.
Qed.
Theorem carry_chain n z U3 U4 s4 us R c :
 let k:=level n in k=z+7 -> length us=z -> lin3xu8_pass.noCarry us=true -> lin3xu0_arr.okPaid s4=true -> Facts k 1 ((U3,lin3xu0_state.Carry)::(U4,s4)::us) ->
 callerState n (windowRows k z) (profile k (S z)) (amount k (S z)) R (indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (rowsRuns (lin3xu0_state.rowsV k 1 false ((U3,lin3xu0_state.Carry)::(U4,s4)::us)) R) dst.
Proof.
 intros k Kz Ln N O4 F Start. cbn [Facts] in F. destruct F as (F3 & _ & _ & F4 & _ & _ & Fs).
 destruct (descent_up n z us Kz Ln N Fs z R c (le_n z) Start) as (d1 & Run1 & At1).
 rewrite firstn_all2 in At1 by lia.
 destruct (four_carry n _ d1 s4 ltac:(fold k;lia) F3 O4 F4 At1) as (d2 & Run2 & At2).
 exists d2. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|].
 replace (lin3xu0_state.rowsV k 1 false ((U3,lin3xu0_state.Carry)::(U4,s4)::us)) with ([rowV k 1 false lin3xu0_state.Carry;rowV k 2 true s4]++lin3xu0_state.rowsV k 3 false us).
 - rewrite lin3f34_rows.rowsRuns_app. exact At2.
 - cbn [lin3xu0_state.rowsV app isCarry]. destruct s4;try discriminate O4;reflexivity.
Qed.
