(* lin3xx7_state, by hand (stage lin3xx7): LISTS OF ROWS IN WHICH A ROW MAY BE A LAW.
   xstate = the states of lin3xv4_state (Old) or Law S f, a row whose visit and reading are proved (lin3xx7_law.LawF), S the slot it leaves, f the front of the register behind it.
   xrowB / xrowsB (tape), xrowG / xrowsG (growth), xnext / xlast (front), xFact / xFacts : the functions of lin3xv4_state with the new case;  xcosts, xgrow : lin3xv4_prod.egrow for these lists;
   three_law, two_law : rows three and two at a law's date on the entry's way down (lin3xv4_three.third_lean, lin3xv4_two.lean_two);  law_again : row two taken once more by the occupied root.
   Level a variable, no cap, no width, no test. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3xx7_law lin3xv4_three lin3xv4_two lin3xv4_prod lin3ya6_again lin3ya6_three lin3xi2_seed lin3e786_rear lin3e786_clock lin3e786_ready lin3e437_six lin3e554_source lin3e729_inner lin3e668_law lin3e671_law lin3xu0_level lin3f27_link lin3f27_fold lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3e221_loop lin3e41_fin lin3e41_tow lin3e437_six lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e584_plan lin3e584_row lin3e596_link lin3e597_fund lin3e601_four lin3e617_path lin3e641_early lin3e642_call lin3e642_pay lin3e647_price lin3e650_pair lin3e650_root lin3e653_find lin3e653_site lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock lin3e729_caller lin3e729_inner lin3e729_ready lin3e729_row lin3e766_roll lin3e766_view lin3r_rules.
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
From L3 Require Import lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay lin3e642_call lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner.
Import ListNotations.
From L3 Require Import lin3e653_site lin3e617_path.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e766_view lin3e766_roll.
Local Open Scope nat_scope.
Local Opaque retryTest retryRow retryParent.
From L3 Require lin3xv4_visit lin3xv4_link lin3xv4_state lin3xu0_row lin3e767_four.


Local Open Scope nat_scope.
Local Notation run := lin3b2_rle.run.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation estate := lin3xv4_state.estate.
Local Notation Reg := lin3xv4_state.Reg.
Local Notation Carry := lin3xu0_state.Carry.
Local Notation Paid := lin3xu0_state.Paid.
Inductive xstate := Old (st:estate) | Law (Sl:list run->list run) (f:lin3f27_link.front).
Definition xCarry (st:xstate) : bool := match st with Old s => lin3xv4_state.eCarry s | Law _ _ => false end.
Definition xPaid (st:xstate) : bool := match st with Old (lin3xv4_state.Reg lin3xu0_state.Paid) => true | _ => false end.
Lemma carry_is st : xCarry st=true -> st=Old (Reg Carry).
Proof. destruct st as [[s|]|Sl f];[destruct s| |];intro H;try discriminate H;reflexivity. Qed.
Lemma paid_is st : xPaid st=true -> st=Old (Reg Paid).
Proof. destruct st as [[s|]|Sl f];[destruct s| |];intro H;try discriminate H;reflexivity. Qed.
Definition xFact k j (st:xstate) : Prop := match st with Old s => lin3xv4_state.eFact k j s | Law Sl f => lin3xx7_law.LawF k j Sl f end.
Definition xrowB k j (b:bool) (st:xstate) (T:list run) : list run := match st with Old s => lin3xv4_state.erowB k j b s T | Law Sl f => lin3xx7_law.lawRow k j (lin3xu0_state.lim k j b) Sl T end.
Definition xrowG k j (b:bool) (st:xstate) : nat := match st with Old s => lin3xv4_state.erowG k j b s | Law _ _ => lin3f27_link.rowGrow (rD k j) (rR k j) (rU k j) (lin3xu0_state.lim k j b) end.
Definition xnext (f:lin3f27_link.front) (U:Z) (st:xstate) : lin3f27_link.front := match st with Old s => lin3xv4_state.enextS f U s | Law _ g => g end.
Fixpoint xrowsB k (j:nat) (b:bool) (us:list (Z*xstate)) (T:list run) : list run := match us with nil => T | (_,st)::us' => xrowB k j b st (xrowsB k (S j) (xCarry st) us' T) end.
Fixpoint xrowsG k (j:nat) (b:bool) (us:list (Z*xstate)) : nat := match us with nil => 0 | (_,st)::us' => xrowG k j b st+xrowsG k (S j) (xCarry st) us' end.
Fixpoint xlast (f:lin3f27_link.front) (us:list (Z*xstate)) : lin3f27_link.front := match us with nil => f | (U,st)::us' => xlast (xnext f U st) us' end.
Fixpoint xFacts k (j:nat) (us:list (Z*xstate)) : Prop := match us with nil => True | (U,st)::us' => xFact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\ xFacts k (S j) us' end.
Fixpoint xcosts k (j:nat) (b:bool) (us:list (Z*xstate)) : nat := match us with nil => 0 | (_,st)::us' => lin3xu0_level.cost k j b+xcosts k (S j) (xCarry st) us' end.
Theorem xgrow n0 : let k:=level (S n0) in forall us,7<=k -> forall j b,xFacts k j us -> xrowsG k j b us<=lin3f27_fold.rowsGrow (List.map (lin3xu0_level.oldV k) (List.seq j (length us)))+xcosts k j b us.
Proof.
 intros k us K. induction us as [|[U st] us IH];intros j b F;[apply Nat.le_0_l|]. cbn [xFacts] in F. destruct F as (F0 & Fu & F9 & F).
 cbn [xrowsG length List.seq List.map xcosts]. pose proof (IH (S j) (xCarry st) F) as B.
 change (lin3xu0_level.oldV k j::List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))) with ([lin3xu0_level.oldV k j]++List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))).
 rewrite lin3xe2_rows.grow_app.
 assert (A:xrowG k j b st<=lin3f27_fold.rowsGrow [lin3xu0_level.oldV k j]+lin3xu0_level.cost k j b).
 { destruct st as [s|Sl f].
   - pose proof (lin3xv4_prod.egrow n0 [(U,s)] K j b) as E. cbn [lin3xv4_state.eFacts lin3xv4_state.erowsG lin3xv4_prod.ecosts length List.seq List.map] in E. rewrite !Nat.add_0_r in E. exact (E (conj F0 (conj Fu (conj F9 Logic.I)))).
   - cbn [xrowG]. unfold lin3xu0_level.oldV,lin3xu0_state.lim,lin3xu0_level.cost. cbv zeta. rewrite lin3xu0_level.grow_one.
     destruct (lin3xu0_row.date_stop k j K) as (Le & _). destruct b;[exact (lin3xu0_level.raise_grow _ _ _ _ Le)|rewrite Nat.add_0_r;apply le_n]. }
 lia.
Qed.
Theorem three_law n Sl f R c :
 let k:=level n in let x:=horizonX k in let y:=horizonY k in
 7<=k -> lin3xx7_law.LawF k 1 Sl f ->
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength y) [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (lin3xx7_law.lawRow k 1 (lin3xu0_row.rM k 1) Sl R) dst.
Proof.
 intros k x y K Lf Start.
 pose proof Lf as (Jm & _ & _ & Vis & _).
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
    as (v & z & Path & St0 & Row).
 assert (D:due ([]++[(secondD k,initialUpper k)]) (thirdLength x)) by exact (conj (link_paid _ _ _ A) I).
 assert (Walk:walkingVisits (dP d) (rowIn d r) (thirdLength x) (callerState n (prefix1 k) d r)).
 { refine (walking_clock n ([]++[(secondD k,initialUpper k)]) _ _ _ x K X _ D).
   change (thirdDate (thirdLength x)<=x). exact (proj1 (third_tail x ltac:(lia))). }
 assert (OK:readyRow d r 2 y (thirdLength x)).
 { change (readyRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 y (thirdLength x)).
   rewrite (start_regular k x ltac:(lia) X). exact (ready_third k x y K X Y). }
 assert (Er:r=lin3xu0_row.rR k 1) by exact (start_regular k x ltac:(lia) X).
 change (lin3xu0_row.rD k 1) with d in Vis. rewrite <-Er in Vis. change (lin3xu0_row.rU k 1) with y in Vis. change (lin3xu0_row.rM k 1) with (thirdLength x) in Vis at 1 3.
 destruct (Vis (callerState n (prefix1 k) d r) R z v (clock_flexible _ _ _ _) Walk St0 Row) as (mid & Run & Out).
 destruct (return_caller n [] _ _ x d r _ [] mid ltac:(lia) V
    (fun i I=>regular_paid3 k x i ltac:(lia) X (proj2 I)) Out) as (dst & w & Move & End & Fields).
 exists dst. split;[exact (evstep_trans _ _ _ _ Path (evstep_trans _ _ _ _ Run Move))|].
 exists w. exact (conj End Fields).
Qed.
Theorem two_law n0 Sl f R c : let n:=S n0 in let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> lin3xx7_law.LawF k 0 Sl f -> lin3e729_inner.beforeTwo n R c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (lin3xx7_law.lawRow k 0 (lin3xu0_row.rM k 0) Sl R) dst.
Proof.
 intros n k C K Lf (z0 & Start & Row). pose proof (lin3e671_law.root_date k K) as F.
 pose proof (proj1 (lin3e668_law.final_bounds k C K F)) as J. pose proof (lin3e653_start.computed_second k K) as X.
 destruct (lin3e786_ready.second_ready k (lin3e653_start.horizonX k) (lin3e668_law.finalCall C) K X J) as [Stop Ready].
 pose proof Lf as (Jm & U13 & Tl & Vis & _).
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (lin3xu0_row.rU k 0) with x in Vis,Tl,Jm,U13. change (lin3xu0_row.rM k 0) with (S m) in *. change (lin3xu0_row.rD k 0) with (lin3e437_six.secondD k) in *. change (lin3xu0_row.rR k 0) with (lin3e554_source.initialUpper k) in *.
 assert (Begin:lin3e786_clock.endClock n C c R x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct (Vis (lin3e786_clock.endClock n C c) R z0 c (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking n C c K F) Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact (lin3e786_rear.low_rear k C _ K F Tl).
Qed.

Theorem law_again n0 Sl f T : let k:=level (S n0) in 7<=k -> lin3xx7_law.LawF k 0 Sl f -> lin3ya6_three.again k (xrowB k 0 false (Law Sl f) T) (xrowB k 0 true (Law Sl f) T).
Proof.
 intros k K (_ & _ & Tl & _). unfold lin3ya6_three.again. cbv zeta. eexists. eexists. split;[exact (lin3ya6_again.low_again k (lin3e671_law.rootDate k) _ K (lin3e671_law.root_date k K) Tl)|reflexivity].
Qed.
