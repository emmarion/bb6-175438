From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e550_first lin3e565_seed lin3e565_tail lin3e570_row lin3e573_guard lin3e584_plan lin3e584_row lin3e601_four lin3e641_early lin3e641_seed
 lin3e642_call lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_initial lin3e648_rules lin3e648_wide lin3e645_wide lin3e650_pair lin3e650_root lin3e653_find lin3e653_site lin3e653_start
 lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e763_chain lin3e763_facts lin3e764_clock lin3e764_frame lin3e764_base lin3e765_back lin3e766_base lin3e766_roll lin3e766_view
 lin3e767_four lin3e767_back lin3e617_path lin3e583_block lin3e786_test lin3e772_test lin3e774_inside lin3e774_residue lin3e581_range lin3e570_block lin3r_rules
 lin3xu0_row lin3xu0_walk lin3xu0_state lin3xu0_arrive lin3xe2_rows lin3f27_fold lin3f27_link lin3f34_rows lin3xu8_visit lin3xu8_good.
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
(* lin3xu8_pass (stage lin3xu8, ROWGEN): THE ENTRY PASSES ROWS FOUR AND UP, each quiet OR SPENT (unpaid at a date 2 mod 4).  Level a variable, row a variable.
   lin3e767_back.ordinary_to_third passes them only through lin3e766_view.retry_row, which asks lin3e766_roll.retryTest (an odd date or the toll): a spent row stopped it.
   Here the pass of one row is pass_core (quiet: retry_row; spent: lin3xu8_visit.spent_visit with the numbers of lin3xu8_good / lin3xu8_visit.spent_room);
   pass_four / pass_up put it in the clock of the entry (the frame of lin3e767_four.fourth_only and of ordinary_to_third, unchanged), and descent is the induction:
   descent: rows 2 .. z+2 with states us (any mix of quiet and Spent, Facts of lin3xu0_state) -> the entry reaches row three with the runs rowsRuns (rowsV k 2 false us) R.
   Mentions no margin / rOK / commonT. *)
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowV := lin3xu0_state.rowV.
Local Notation Fact := lin3xu0_state.Fact.
Local Notation Facts := lin3xu0_state.Facts.
Local Notation isCarry := lin3xu0_state.isCarry.
Local Notation ud := lin3xe2_rows.ud.
Local Notation md := lin3xe2_rows.md.
Lemma due_last D d r j : due (D++[(d,r)]) j -> forall l,l<=j -> lin3e583_block.routePaid d r l.
Proof.
 induction D as [|[v w] D IH];intro H.
 - exact (proj1 H).
 - exact (IH (proj2 H)).
Qed.
Section Core.
Variables (n i:nat).
Let k := level n.
Hypothesis K : 7<=k.
Hypothesis Ik : i+7<=k.
Let d := profile k i.
Let r := amount k i.
Theorem pass_core D R c y st u m :
 md k i=m -> ud k i=u ->
 walkingVisits (dP d) (rowIn d r) m (callerState n D d r) ->
 priceStop d r m u -> readyRow d r (3+i) u m -> 9<=u ->
 (forall l,l<=thirdLength u -> lin3e583_block.routePaid d r l) ->
 (forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l) ->
 isCarry st=false -> Fact k (S (S i)) st ->
 callerState n D d r R u y c -> returnedRow d r u y [] ->
 exists dst,c -[tm]->* dst /\ callerState n D d r (rowsRuns [rowV k (S (S i)) false st] R) m [] dst.
Proof.
 intros Em Eu Walk Stop Ready U9 Route Fund Nc F Start Out.
 assert (Q:lin3xu0_arrive.quiet st=true \/ st=lin3xu0_state.Spent) by (destruct st;auto;discriminate Nc).
 destruct Q as [Q | Sp];[|subst st].
 - destruct (lin3xu0_arrive.up_same k i st Q F) as (E & O). rewrite Em,Eu in O.
   destruct (retry_row _ d r (3+i) u m R y c [] (clock_flexible _ _ _ _) Walk U9 Stop Ready (lin3xe2_rows.one_test _ _ _ _ _ _ O) Start Out) as (dst & Run & At).
   change (runsZ (Pnx (dP d)) [] R) with R in At. rewrite (lin3xe2_rows.one_runs d r u m (3+i) R O) in At.
   exists dst. split;[exact Run|]. rewrite E. unfold lin3xe2_rows.rowP. rewrite Em,Eu. exact At.
 - cbn [Fact] in F. cbv zeta in F.
   change (lin3xu0_row.rD k (S (S i))) with d in F. change (lin3xu0_row.rR k (S (S i))) with r in F.
   rewrite (lin3xu0_row.up_date k i),(lin3xu0_row.up_dead k i),Em,Eu in F.
   destruct F as ((Ev & Lt1 & X12 & Ap & Tl & Toll & W1 & W2) & M4 & Ch).
   pose proof (proj1 (lin3e786_test.phase_two u ltac:(lia)) M4) as Ph.
   assert (Lt:u<m) by lia.
   destruct (lin3e772_test.limit_mark d r (3+i) u m Ready Stop Lt) as (Pos & Dig).
   assert (Over:(dM d<rowPrice d r u)%Z) by (destruct Stop as (_ & [E|E] & _);[lia|exact E]).
   destruct (lin3e648_wide.profiles k i K ltac:(lia)) as (Dv & Rg & _).
   destruct (lin3e645_wide.all_width k i K ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
   assert (TP:lin3e774_inside.trainPrice d (rowPrice d r u)).
   { split;[exact Pos|]. split;[exact Ch|].
     intro Mi. exact (lin3xu8_good.profile_good k i (rowPrice d r u) ltac:(lia) ltac:(lia) ltac:(lia) Dig Mi). }
   assert (V0:(0<=rowPrice d r (thirdDate (thirdLength u)))%Z).
   { refine (proj1 (lin3e570_block.price_bounds d r _ (Fund _ _))). unfold thirdDate in *. lia. }
   pose proof (lin3xu8_visit.spent_room d r u Rg (Route _ (le_n _)) V0 (proj2 (lin3e774_inside.train_limits d _ (proj1 Rg) TP))) as Room.
   destruct (lin3xu8_visit.spent_visit _ d r (3+i) u m R y c (clock_flexible _ _ _ _) Walk Lt Ph Ready (conj Over Tl) TP Room Start Out) as (dst & Run & At).
   exists dst. split;[exact Run|]. unfold rowV,lin3xu0_state.lim. cbv zeta. rewrite (lin3xu0_row.up_date k i),(lin3xu0_row.up_dead k i),Em,Eu.
   cbn [lin3f27_fold.rowsRuns]. exact At.
Qed.
End Core.
(* ROW FOUR: the frame of lin3e767_four.fourth_only *)
Theorem pass_four n R c st :
 let k:=level n in 7<=k -> isCarry st=false -> Fact k 2 st ->
 callerState n (windowRows k 0) (profile k 1) (amount k 1) R (indexAge k 0) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (rowsRuns [rowV k 2 false st] R) dst.
Proof.
 intros k K Nc F Start. set (a:=k-7). assert (E:k=a+7) by (unfold a;lia).
 set (x:=horizonX k). set (y:=horizonY k). set (u:=fourthAge k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 pose proof (proj2 (third_room k a x y E X Y)) as T.
 change (visits_left (S a)<=thirdLength y) in T.
 pose proof (proj1 (initial_rules k a 5 E)) as V.
 pose proof (fourth_limit n a x y E X Y) as H.
 pose proof (left_enough (S a)) as L.
 pose proof (provision_bounds k 0 _ _ K (proj1 (fourth_facts k a E)) (proj1 V)) as G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength y)) as P.
 change (priceStop (profile k 0) (amount k 0) (thirdLength y) u) in P.
 destruct (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) T G V H P) as (B & Small).
 pose proof (third_tail x ltac:(pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X)));lia)) as R0.
 assert (Y0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);change (visits_left (S a)<=(y-9)/4) in T;lia).
 pose proof (third_tail y Y0) as Ty.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _)) as A.
 assert (Walk:walkingVisits (dP (profile k 0)) (rowIn (profile k 0) (amount k 0)) (thirdLength y)
   (callerState n (prefix2 k) (profile k 0) (amount k 0))).
 { refine (walking_clock n (prefix2 k) _ _ _ x K X _ _).
   - change (thirdDate (thirdDate (thirdLength y))<=x).
     pose proof (proj1 (proj2 Y)). unfold thirdDate in *. lia.
   - split.
     + intros i I. change (i<=thirdDate (thirdLength y)) in I.
       exact (link_paid _ _ _ (A 0 ltac:(lia)) i (Nat.le_trans _ _ _ I (Nat.le_trans _ _ _ (proj1 Ty) (proj1 (proj2 Y))))).
     + exact (conj (link_paid _ _ _ (A 1 ltac:(lia))) I). }
 assert (Fund:forall i,thirdDate (thirdLength u)<=i<u -> rowFund (profile k 0) (amount k 0) i).
 { intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))). }
 assert (U9:9<=u) by lia.
 destruct (return_caller n (prefix2 k) (profile k 0) (amount k 0) u (profile k 1) (amount k 1) R [] c U9
    Small Fund Start) as (v & z & Run & End & Out).
 pose proof (lin3e764_base.base_carry n 0 a E) as Fr. destruct Fr as (_ & _ & Due & _).
 change (windowRows k 0) with (prefix2 k++[(profile k 0,amount k 0)]) in Due.
 pose proof (due_last _ _ _ _ Due) as Route.
 destruct (pass_core n 0 K ltac:(lia) (prefix2 k) R v z st u (thirdLength y) eq_refl eq_refl Walk P
    (ready_higher k 0 _ (S a) _ _ K ltac:(lia) (fourth_facts k a E) ltac:(auto)) U9 Route Fund Nc F End Out) as (dst & Move & At).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
(* ROW 3+i: the frame of one step of lin3e767_back.ordinary_to_third *)
Theorem pass_up n i R c st :
 let k:=level n in 7<=k -> S i+7<=k -> isCarry st=false -> Fact k (S (S (S i))) st ->
 callerState n (windowRows k (S i)) (profile k (S (S i))) (amount k (S (S i))) R (indexAge k (S i)) [] c ->
 exists dst,c -[tm]->* dst /\ callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) (rowsRuns [rowV k (S (S (S i))) false st] R) (indexAge k i) [] dst.
Proof.
 intros k K I Nc F Start. set (a:=k-8-i). assert (E:k=S i+a+7) by (unfold a;lia).
 pose proof (carry_frame n i i (S a) ltac:(fold k;lia) (le_n i)) as Frame. fold k in Frame.
 pose proof (carry_frame n (S i) (S i) a ltac:(fold k;lia) (le_n _)) as Frame2. fold k in Frame2.
 unfold indexAge in *. cbn [ordinary] in Start,Frame2.
 destruct (ordinary k i) as [m site] eqn:Ord. cbn [fst] in Start |- *.
 destruct Frame as (L & H & U & V). destruct Frame2 as (_ & _ & Due & _).
 set (d:=profile k (S i)) in *. set (r:=amount k (S i)) in *.
 set (u:=limitAt d r m) in *.
 set (D:=windowRows k i). fold k D d r in H,U,V.
 pose proof (generated_facts k (S i) (S a) ltac:(lia) ltac:(lia)) as Fs.
 pose proof (profile_rules k (S i) _ _ _ 5 K ltac:(lia) Fs ltac:(lia)) as Rules.
 pose proof (provision_bounds k _ _ _ K (proj1 Fs) (proj1 Rules)) as G.
 fold d r in Rules,G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec d r m) as P. fold u in P.
 pose proof (left_enough (S a)) as T.
 destruct (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) L G Rules (proj1 V) P) as (B & Small).
 assert (Pay:forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l).
 { intros l Y. exact (proj1 (proj2 (proj2 Rules)) _ (proj2 (proj2 P) l (proj2 Y))). }
 pose proof (walking_clock n D (dP d) (rowIn d r) m (horizonX k) K (computed_second k K) H U) as Walk.
 assert (U9:9<=u) by lia.
 destruct (return_caller n D d r u _ _ R [] c U9 Small Pay Start) as (v & w & Run & End & Out).
 change (windowRows k (S i)) with (D++[(d,r)]) in Due.
 pose proof (due_last _ _ _ _ Due) as Route.
 assert (Em:md k (S i)=m) by (cbn [md];unfold indexAge;rewrite Ord;reflexivity).
 assert (Eu:ud k (S i)=u) by (unfold ud;rewrite Em;reflexivity).
 destruct (pass_core n (S i) K ltac:(lia) D R v w st u m Em Eu Walk P
    (ready_higher k (S i) _ (S a) _ _ K ltac:(lia) Fs ltac:(lia)) U9 Route Pay Nc F End Out) as (dst & Move & At).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
(* ---- THE DESCENT, rows 2 .. 2+i *)
Definition noCarry (us:list (Z*lin3xu0_state.rstate)) : bool := List.forallb (fun p=>negb (isCarry (snd p))) us.
Lemma rowsV_snoc k us x : forall j,noCarry us=true ->
 lin3xu0_state.rowsV k j false (us++[x])=lin3xu0_state.rowsV k j false us++[rowV k (j+length us) false (snd x)].
Proof.
 induction us as [|[U st] us IH];intros j N.
 - destruct x as [U st]. cbn. rewrite Nat.add_0_r. reflexivity.
 - cbn [noCarry List.forallb snd] in N. apply andb_prop in N. destruct N as (N0 & N).
   cbn [app lin3xu0_state.rowsV]. destruct (isCarry st);[discriminate N0|]. rewrite (IH (S j) N). cbn [length]. rewrite Nat.add_succ_r. reflexivity.
Qed.
Lemma facts_nth k us : forall j i,Facts k j us -> i<length us -> Fact k (j+i) (snd (nth i us (0%Z,lin3xu0_state.Paid))).
Proof.
 induction us as [|[U st] us IH];intros j i F L;[cbn in L;lia|].
 destruct i as [|i];cbn [Facts] in F.
 - rewrite Nat.add_0_r. exact (proj1 F).
 - rewrite Nat.add_succ_r. exact (IH (S j) i (proj2 (proj2 (proj2 F))) ltac:(cbn in L;lia)).
Qed.
Lemma nocarry_nth us : forall i,noCarry us=true -> i<length us -> isCarry (snd (nth i us (0%Z,lin3xu0_state.Paid)))=false.
Proof.
 induction us as [|[U st] us IH];intros i N L;[cbn in L;lia|].
 cbn [noCarry List.forallb snd] in N. apply andb_prop in N. destruct N as (N0 & N).
 destruct i as [|i];cbn [nth snd].
 - destruct (isCarry st);[discriminate N0|reflexivity].
 - exact (IH i N ltac:(cbn in L;lia)).
Qed.
Lemma firstn_snoc {A} (l:list A) a : forall i,i<length l -> firstn (S i) l=firstn i l++[nth i l a].
Proof.
 induction l as [|b l IH];intros i L;[cbn in L;lia|].
 destruct i as [|i];[reflexivity|]. cbn [firstn nth app]. rewrite <-(IH i ltac:(cbn in L;lia)). reflexivity.
Qed.
Lemma nocarry_firstn us : forall i,noCarry us=true -> noCarry (firstn i us)=true.
Proof.
 induction us as [|p us IH];intros i N;[destruct i;reflexivity|]. destruct i as [|i];[reflexivity|].
 cbn [noCarry List.forallb firstn] in N|-*. apply andb_prop in N. destruct N as (N0 & N). rewrite N0. exact (IH i N).
Qed.
Theorem descent n z us :
 let k:=level n in k=z+7 -> length us=S z -> noCarry us=true -> Facts k 2 us ->
 forall i R c,i<=z -> callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) R (indexAge k i) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (rowsRuns (lin3xu0_state.rowsV k 2 false (firstn (S i) us)) R) dst.
Proof.
 intros k Kz Ln N Fs i. induction i as [|i IH];intros R c I Start.
 - rewrite (firstn_snoc us (0%Z,lin3xu0_state.Paid) 0 ltac:(lia)). cbn [firstn app].
   destruct (nth 0 us (0%Z,lin3xu0_state.Paid)) as [U st] eqn:Nt.
   pose proof (facts_nth k us 2 0 Fs ltac:(lia)) as F. pose proof (nocarry_nth us 0 N ltac:(lia)) as Nc. rewrite Nt in F,Nc. cbn [snd] in F,Nc.
   exact (pass_four n R c st ltac:(fold k;lia) Nc F Start).
 -
   pose proof (facts_nth k us 2 (S i) Fs ltac:(lia)) as F1. pose proof (nocarry_nth us (S i) N ltac:(lia)) as Nc1.
   set (st:=snd (nth (S i) us (0%Z,lin3xu0_state.Paid))) in *.
   destruct (pass_up n i R c st ltac:(fold k;lia) ltac:(fold k;lia) Nc1 F1 Start) as (mid & Run & At).
   destruct (IH _ mid ltac:(lia) At) as (dst & Move & Done).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Move)|].
   rewrite (firstn_snoc us (0%Z,lin3xu0_state.Paid) (S i) ltac:(lia)),rowsV_snoc by exact (nocarry_firstn us _ N).
   rewrite lin3f34_rows.rowsRuns_app. rewrite firstn_length,Nat.min_l by lia. exact Done.
Qed.
