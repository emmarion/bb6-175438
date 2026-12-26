(* lin3xz1_state (stage lin3xz1; lin3xy4_state by work/lin3xz1/gen10.py): THE STATES OF THE ROWS WHEN THE EXIT FRONT MAY DEPEND ON THE RAISE.
     nx : bool -> front -> front: a row whose date is one before its deadline leaves F1 on another front than the same row with its deadline raised by one.
     The other clauses of AnyF, the lists and the costs are those of lin3xy4_state; old : its states;  old_any : its facts.  Level a variable, no cap, no width, no test. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3xy4_state.
From L3 Require lin3e20_zone lin3xy4_raise lin3xy4_gate lin3xx7_state lin3e666_tail lin3e674_clock lin3e729_caller lin3e786_rear lin3e671_law lin3e716_fields lin3xx7_law lin3xv4_three lin3xv4_two lin3xv4_prod lin3ya6_again lin3ya6_three lin3xi2_seed lin3e786_rear lin3e786_clock lin3e786_ready lin3e437_six lin3e554_source lin3e729_inner lin3e668_law lin3e671_law lin3xu0_level lin3f27_link lin3f27_fold lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3e221_loop lin3e41_fin lin3e41_tow lin3e437_six lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e584_plan lin3e584_row lin3e596_link lin3e597_fund lin3e601_four lin3e617_path lin3e641_early lin3e642_call lin3e642_pay lin3e647_price lin3e650_pair lin3e650_root lin3e653_find lin3e653_site lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock lin3e729_caller lin3e729_inner lin3e729_ready lin3e729_row lin3e766_roll lin3e766_view lin3r_rules.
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
Local Notation front := lin3f27_link.front.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation returnedRow := lin3e729_caller.returnedRow.
Local Notation walks := lin3e672_lean.walks.
Local Notation rootDate := lin3e671_law.rootDate.
Inductive xstate := Old (st:estate) | Any (c:bool) (Bd:bool->list run->list run) (nx:bool->front->front).
(* what a visit of row j hands to the runs above: nothing, or one visit of row j+1 at its own deadline *)
Definition Child k j (c:bool) (R U:list run) : Prop := if c then walks (dP (rD k (S j))) (rowIn (rD k (S j)) (rR k (S j)) (rM k (S j))) [] R [] U else U=R.
Definition AnyF k j (c:bool) (Bd:bool->list run->list run) (nx:bool->front->front) : Prop := let d:=rD k j in let r:=rR k j in let u:=rU k j in let m:=rM k j in let P:=dP d in
 u<m /\ 13<=u /\
 (forall A R U z c0,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A -> Child k j c R U -> A R u z c0 -> returnedRow d r u z [] ->
   exists dst,c0 -[tm]->* dst /\ A (Bd false U) m [] dst) /\
 (forall T,walks P (rowIn d r m) [] (Bd false T) [] (Bd true T)) /\
 (forall b fr lo hi,(b=true -> lin3xu0_state.raisedOK k j /\ fr<>FV) -> Z.to_nat (10+Z.of_nat j-536870912)+(lin3e20_zone.Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r u (lin3xu0_state.lim k j b)+4<=lin3e714_train.limit P ->
   lin3ya8_z_xv4_link.walkB (10+Z.of_nat j)%Z P (fr,3) (nx b fr,3) lo hi (lin3f27_link.rowGrow d r u (lin3xu0_state.lim k j b)) 1 (Bd b)) /\
 (c=true -> lin3xu0_state.raisedOK k (S j) /\ forall b f,nx b f<>FV) /\
 (j=0 -> forall T,lin3e716_fields.secondRear k (rootDate k) (Bd false T)) /\
 (u mod 4=3 -> forall b f,f<>F1 -> nx b f=F1).
Definition xCarry (st:xstate) : bool := match st with Old _ => false | Any c _ _ => c end.
Definition xFact k j (st:xstate) : Prop := match st with Old s => lin3xv4_state.eFact k j s /\ s<>Reg Carry | Any c Bd nx => AnyF k j c Bd nx end.
Definition xrowB k j (b:bool) (st:xstate) (T:list run) : list run := match st with Old s => lin3xv4_state.erowB k j b s T | Any _ Bd _ => Bd b T end.
Definition xrowG k j (b:bool) (st:xstate) : nat := match st with Old s => lin3xv4_state.erowG k j b s | Any _ _ _ => lin3f27_link.rowGrow (rD k j) (rR k j) (rU k j) (lin3xu0_state.lim k j b) end.
Definition xnext (b:bool) (f:front) (U:Z) (st:xstate) : front := match st with Old s => lin3xv4_state.enextS f U s | Any _ _ nx => nx b f end.
Fixpoint xrowsB k (j:nat) (b:bool) (us:list (Z*xstate)) (T:list run) : list run := match us with nil => T | (_,st)::us' => xrowB k j b st (xrowsB k (S j) (xCarry st) us' T) end.
Fixpoint xrowsG k (j:nat) (b:bool) (us:list (Z*xstate)) : nat := match us with nil => 0 | (_,st)::us' => xrowG k j b st+xrowsG k (S j) (xCarry st) us' end.
Fixpoint xlast (b:bool) (f:lin3f27_link.front) (us:list (Z*xstate)) : lin3f27_link.front := match us with nil => f | (U,st)::us' => xlast (xCarry st) (xnext b f U st) us' end.
Fixpoint xFacts k (j:nat) (us:list (Z*xstate)) : Prop := match us with nil => True | (U,st)::us' => xFact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\ xFacts k (S j) us' end.
Fixpoint xcosts k (j:nat) (b:bool) (us:list (Z*xstate)) : nat := match us with nil => 0 | (_,st)::us' => lin3xu0_level.cost k j b+xcosts k (S j) (xCarry st) us' end.
Theorem xgrow n0 : let k:=level (S n0) in forall us,7<=k -> forall j b,xFacts k j us -> xrowsG k j b us<=lin3f27_fold.rowsGrow (List.map (lin3xu0_level.oldV k) (List.seq j (length us)))+xcosts k j b us.
Proof.
 intros k us K. induction us as [|[U st] us IH];intros j b F;[apply Nat.le_0_l|]. cbn [xFacts] in F. destruct F as (F0 & Fu & F9 & F).
 cbn [xrowsG length List.seq List.map xcosts]. pose proof (IH (S j) (xCarry st) F) as B.
 change (lin3xu0_level.oldV k j::List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))) with ([lin3xu0_level.oldV k j]++List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))).
 rewrite lin3xe2_rows.grow_app.
 assert (A:xrowG k j b st<=lin3f27_fold.rowsGrow [lin3xu0_level.oldV k j]+lin3xu0_level.cost k j b).
 { destruct st as [s|c0 B0 nx0].
   - pose proof (lin3xv4_prod.egrow n0 [(U,s)] K j b) as E. cbn [lin3xv4_state.eFacts lin3xv4_state.erowsG lin3xv4_prod.ecosts length List.seq List.map] in E. rewrite !Nat.add_0_r in E. exact (E (conj (proj1 F0) (conj Fu (conj F9 Logic.I)))).
   - cbn [xrowG]. unfold lin3xu0_level.oldV,lin3xu0_state.lim,lin3xu0_level.cost. cbv zeta. rewrite lin3xu0_level.grow_one.
     destruct (lin3xu0_row.date_stop k j K) as (Le & _). destruct b;[exact (lin3xu0_level.raise_grow _ _ _ _ Le)|rewrite Nat.add_0_r;apply le_n]. }
 lia.
Qed.
(* one more visit of any untied state at its deadline *)
Theorem raise_x k j st T : 7<=k -> j+4<=k -> rU k j<rM k j -> xFact k j st -> walks (dP (rD k j)) (rowIn (rD k j) (rR k j) (rM k j)) [] (xrowB k j false st T) [] (xrowB k j true st T).
Proof. intros K J Un F. destruct st as [s|c Bd nx];[exact (lin3xy4_raise.raise_state k j K J Un (lin3xx7_state.Old s) T (proj1 F))|exact (proj1 (proj2 (proj2 (proj2 F))) T)]. Qed.
Theorem child_walk k j c us X : 7<=k -> S j+4<=k -> (c=true -> match us with (_,s)::_ => xFact k (S j) s /\ rU k (S j)<rM k (S j) | nil => False end) -> Child k j c (xrowsB k (S j) false us X) (xrowsB k (S j) c us X).
Proof.
 intros K J H. unfold Child. destruct c;[|reflexivity]. specialize (H eq_refl). destruct us as [|[U s] us];[contradiction|]. destruct H as (F & Un). cbn [xrowsB]. exact (raise_x k (S j) s _ K J Un F).
Qed.
Theorem three_site n c0 Bd nx R U c :
 let k:=level n in let x:=horizonX k in let y:=horizonY k in
 7<=k -> AnyF k 1 c0 Bd nx -> Child k 1 c0 R U ->
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength y) [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (Bd false U) dst.
Proof.
 intros k x y K Lf Up Start.
 pose proof Lf as (Jm & _ & Vis & _).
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
 change (lin3xu0_row.rD k 1) with d in Vis. rewrite <-Er in Vis. change (lin3xu0_row.rU k 1) with y in Vis. change (lin3xu0_row.rM k 1) with (thirdLength x) in Vis.
 destruct (Vis (callerState n (prefix1 k) d r) R U z v (clock_flexible _ _ _ _) Walk Up St0 Row) as (mid & Run & Out).
 destruct (return_caller n [] _ _ x d r _ [] mid ltac:(lia) V
    (fun i I=>regular_paid3 k x i ltac:(lia) X (proj2 I)) Out) as (dst & w & Move & End & Fields).
 exists dst. split;[exact (evstep_trans _ _ _ _ Path (evstep_trans _ _ _ _ Run Move))|].
 exists w. exact (conj End Fields).
Qed.
Theorem two_site n0 c0 Bd nx R U c : let n:=S n0 in let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> AnyF k 0 c0 Bd nx -> Child k 0 c0 R U -> lin3e729_inner.beforeTwo n R c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (Bd false U) dst.
Proof.
 intros n k C K Lf Up (z0 & Start & Row). pose proof (lin3e671_law.root_date k K) as F.
 pose proof (proj1 (lin3e668_law.final_bounds k C K F)) as J. pose proof (lin3e653_start.computed_second k K) as X.
 destruct (lin3e786_ready.second_ready k (lin3e653_start.horizonX k) (lin3e668_law.finalCall C) K X J) as [Stop Ready].
 pose proof Lf as (Jm & U13 & Vis & _ & _ & _ & Re & _). specialize (Re eq_refl U). fold k C in Re.
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (lin3xu0_row.rU k 0) with x in Vis,Jm,U13. change (lin3xu0_row.rM k 0) with (S m) in *. change (lin3xu0_row.rD k 0) with (lin3e437_six.secondD k) in *. change (lin3xu0_row.rR k 0) with (lin3e554_source.initialUpper k) in *.
 assert (Begin:lin3e786_clock.endClock n C c R x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct (Vis (lin3e786_clock.endClock n C c) R U z0 c (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking n C c K F) Up Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact Re.
Qed.

Theorem old_any k j c Bd nx : lin3xy4_state.AnyF k j c Bd nx -> AnyF k j c Bd (fun _=>nx).
Proof.
 intros (A & B & C & D & E & F & G & H). split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|]. split;[exact E|].
 split;[intro Y;destruct (F Y) as (F1' & F2);exact (conj F1' (fun _=>F2))|]. split;[exact G|]. exact (fun M _=>H M).
Qed.
