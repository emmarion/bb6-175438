From BusyCoq Require Individual62 TM.
From L3 Require lin3xw7_ready.
From L3 Require lin3e20_zone lin3e221_loop lin3e41_tow lin3e550_first lin3e565_seed lin3e565_tail lin3e570_row lin3e573_guard lin3e584_plan lin3e584_row lin3e601_four lin3e641_early lin3e641_seed
 lin3e642_call lin3e642_pay lin3e644_transfer lin3e647_price lin3e648_initial lin3e648_rules lin3e648_wide lin3e645_wide lin3e650_pair lin3e650_root lin3e653_find lin3e653_site lin3e653_start
 lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e763_chain lin3e763_facts lin3e764_clock lin3e764_frame lin3e764_base lin3e765_back lin3e766_base lin3e766_roll lin3e766_view
 lin3e767_four lin3e767_back lin3e617_path lin3e583_block lin3e786_test lin3e772_test lin3e774_inside lin3e774_residue lin3e581_range lin3e570_block lin3r_rules
 lin3xu0_row lin3xu0_walk lin3xu0_state lin3xu0_arrive lin3xe2_rows lin3f27_fold lin3f27_link lin3f34_rows lin3xu8_visit lin3xu8_good lin3xu8_pass lin3xv4_state lin3xv4_pass lin3xv4_three lin3xy4_state lin3xx7_ready lin3xx7_slot lin3e570_slots lin3e566_stream lin3e672_lean lin3e525_tick lin3e769_ready lin3e658_general lin3e771_retry lin3e573_order lin3e230_cost lin3xu8_three lin3e767_four lin3xu8_carry lin3xu0_arr.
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
(* lin3xz2_pass (stage lin3xz2; the text of lin3xy4_pass with nextOK, linked and linked_next generalised; the other proofs unchanged): THE ENTRY PASSES ROWS THREE AND UP, ANY LIST OF STATES of lin3xy4_state in which
     the row above a carrying row takes one more visit at its deadline (Raises: the row is an argument, nothing is asked of its date).  lin3xy4_pass asked date < deadline: lin3xy4_state.raise_x gives Raises then; lin3xz2_row.tie_visit gives it at date = deadline.
   Level a variable, no cap, no width, no test. *)
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowV := lin3xu0_state.rowV.
Local Notation Fact := lin3xu0_state.Fact.
Local Notation Facts := lin3xu0_state.Facts.
Local Notation isCarry := lin3xu0_state.isCarry.
Local Notation ud := lin3xe2_rows.ud.
Local Notation md := lin3xe2_rows.md.
Local Notation Reg := lin3xv4_state.Reg.
From L3 Require Import lin3xy4_state.
Definition Raises k j (st:xstate) : Prop := forall T,lin3e672_lean.walks (dP (lin3xu0_row.rD k j)) (rowIn (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) (lin3xu0_row.rM k j)) [] (xrowB k j false st T) [] (xrowB k j true st T).
Definition nextOK k (j:nat) (st:xstate) (us:list (Z*xstate)) : Prop :=
 xCarry st=true -> match us with (_,s)::_ => Raises k j s | nil => False end.
Lemma next_walk k j c us X : (c=true -> match us with (_,s)::_ => Raises k (S j) s | nil => False end) -> Child k j c (xrowsB k (S j) false us X) (xrowsB k (S j) c us X).
Proof. intro H. unfold Child. destruct c;[|reflexivity]. specialize (H eq_refl). destruct us as [|[U s] us];[contradiction|]. exact (H _). Qed.
Section Core.
Variables (n i:nat).
Let k := level n.
Hypothesis K : 7<=k.
Hypothesis Ik : i+7<=k.
Let d := profile k i.
Let r := amount k i.
Theorem pass_coreL D X c y U st us u m :
 md k i=m -> ud k i=u ->
 walkingVisits (dP d) (rowIn d r) m (callerState n D d r) ->
 priceStop d r m u -> readyRow d r (3+i) u m -> 9<=u ->
 (forall l,l<=thirdLength u -> lin3e583_block.routePaid d r l) ->
 (forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l) ->
 nextOK k (3+i) st us -> xFact k (S (S i)) st ->
 callerState n D d r (xrowsB k (3+i) false us X) u y c -> returnedRow d r u y [] ->
 exists dst,c -[tm]->* dst /\ callerState n D d r (xrowsB k (S (S i)) false ((U,st)::us) X) m [] dst.
Proof.
 intros Em Eu Walk Stop Ready U9 Route Fund Nx F Start Out. cbn [xrowsB]. destruct st as [s|c0 Bd nx].
 - destruct F as (F & Nc). assert (Nc':lin3xv4_state.eCarry s=false) by (destruct s as [s|];[destruct s;try reflexivity;exfalso;exact (Nc eq_refl)|reflexivity]).
   exact (lin3xv4_pass.coreE n i K Ik D _ c y s u m Em Eu Walk Stop Ready U9 Route Fund Nc' F Start Out).
 - pose proof (next_walk k (S (S i)) c0 us X Nx) as Up. cbn [xFact] in F. destruct F as (Jm & U13 & Vis & _).
   change (lin3xu0_row.rD k (S (S i))) with d in Vis. change (lin3xu0_row.rR k (S (S i))) with r in Vis. rewrite (lin3xu0_row.up_date k i),(lin3xu0_row.up_dead k i),Em,Eu in Vis.
   exact (Vis (callerState n D d r) _ _ y c (clock_flexible _ _ _ _) Walk Up Start Out).
Qed.
End Core.
Theorem pass_fourL n X0 c U0 st us :
 let k:=level n in 7<=k -> nextOK k 3 st us -> xFact k 2 st ->
 callerState n (windowRows k 0) (profile k 1) (amount k 1) (xrowsB k 3 false us X0) (indexAge k 0) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (xrowsB k 2 false ((U0,st)::us) X0) dst.
Proof.
 intros k K Nc F Start. set (R:=xrowsB k 3 false us X0) in Start. set (a:=k-7). assert (E:k=a+7) by (unfold a;lia).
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
 pose proof (lin3xu8_pass.due_last _ _ _ _ Due) as Route.
 destruct (pass_coreL n 0 K ltac:(lia) (prefix2 k) X0 v z U0 st us u (thirdLength y) eq_refl eq_refl Walk P
    (ready_higher k 0 _ (S a) _ _ K ltac:(lia) (fourth_facts k a E) ltac:(auto)) U9 Route Fund Nc F End Out) as (dst & Move & At).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
Theorem pass_upL n i X0 c U0 st us :
 let k:=level n in 7<=k -> S i+7<=k -> nextOK k (4+i) st us -> xFact k (S (S (S i))) st ->
 callerState n (windowRows k (S i)) (profile k (S (S i))) (amount k (S (S i))) (xrowsB k (4+i) false us X0) (indexAge k (S i)) [] c ->
 exists dst,c -[tm]->* dst /\ callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) (xrowsB k (S (S (S i))) false ((U0,st)::us) X0) (indexAge k i) [] dst.
Proof.
 intros k K I Nc F Start. set (R:=xrowsB k (4+i) false us X0) in Start. set (a:=k-8-i). assert (E:k=S i+a+7) by (unfold a;lia).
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
 pose proof (lin3xu8_pass.due_last _ _ _ _ Due) as Route.
 assert (Em:md k (S i)=m) by (cbn [md];unfold indexAge;rewrite Ord;reflexivity).
 assert (Eu:ud k (S i)=u) by (unfold ud;rewrite Em;reflexivity).
 destruct (pass_coreL n (S i) K ltac:(lia) D X0 v w U0 st us u m Em Eu Walk P
    (ready_higher k (S i) _ (S a) _ _ K ltac:(lia) Fs ltac:(lia)) U9 Route Pay Nc F End Out) as (dst & Move & At).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
(* ---- THE DESCENT *)
Fixpoint linked k (j:nat) (us:list (Z*xstate)) : Prop := match us with
 | nil => True | (_,st)::us' => nextOK k (S j) st us' /\ linked k (S j) us' end.
Lemma linked_next k j U st us : linked k j ((U,st)::us) -> nextOK k (S j) st us.
Proof. intros (L & _). exact L. Qed.
Lemma linked_skip k us : forall i j,linked k j us -> linked k (j+i) (skipn i us).
Proof.
 induction us as [|[U st] us IH];intros i j L;[destruct i;exact Logic.I|]. destruct i as [|i];[rewrite Nat.add_0_r;exact L|].
 cbn [linked skipn] in L|-*. rewrite Nat.add_succ_r. exact (IH i (S j) (proj2 L)).
Qed.
Lemma facts_skip k us : forall i j,xFacts k j us -> xFacts k (j+i) (skipn i us).
Proof.
 induction us as [|[U st] us IH];intros i j F;[destruct i;exact Logic.I|]. destruct i as [|i];[rewrite Nat.add_0_r;exact F|].
 cbn [xFacts skipn] in F|-*. rewrite Nat.add_succ_r. exact (IH i (S j) (proj2 (proj2 (proj2 F)))).
Qed.
Lemma skip_cons {A} (l:list A) : forall i,i<length l -> exists a,skipn i l=a::skipn (S i) l.
Proof.
 induction l as [|b l IH];intros i L;[cbn in L;lia|]. destruct i as [|i];[exists b;reflexivity|]. exact (IH i ltac:(cbn in L;lia)).
Qed.
(* rows 3 .. i+2 passed: from row i+3's caller to row four's *)
Theorem descent_upL n z us X :
 let k:=level n in k=z+7 -> length us=S z -> linked k 2 us -> xFacts k 2 us ->
 forall i c,i<=z -> callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) (xrowsB k (3+i) false (skipn (S i) us) X) (indexAge k i) [] c ->
 exists dst,c -[tm]->* dst /\ callerState n (windowRows k 0) (profile k 1) (amount k 1) (xrowsB k 3 false (skipn 1 us) X) (indexAge k 0) [] dst.
Proof.
 intros k Kz Ln L Fs i. induction i as [|i IH];intros c I Start.
 - exists c. split;[apply evstep_refl|exact Start].
 - destruct (skip_cons us (S i) ltac:(lia)) as ((U,st) & E).
   pose proof (linked_skip k us (S i) 2 L) as L1. pose proof (facts_skip k us (S i) 2 Fs) as F1. rewrite E in L1,F1. pose proof F1 as F2. cbn [xFacts] in F2. destruct F2 as (F0 & _ & _ & F2).
   destruct (pass_upL n i X c U st (skipn (S (S i)) us) ltac:(fold k;lia) ltac:(fold k;lia) (linked_next k (3+i) U st _ L1) F0 Start) as (mid & Run & At).
   rewrite <-E in At. destruct (IH mid ltac:(lia) At) as (dst & Move & Done).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Move)|exact Done].
Qed.
Theorem descentL n z us X c :
 let k:=level n in k=z+7 -> length us=S z -> linked k 2 us -> xFacts k 2 us ->
 callerState n (windowRows k z) (profile k (S z)) (amount k (S z)) X (indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (xrowsB k 2 false us X) dst.
Proof.
 intros k Kz Ln L Fs Start.
 destruct (descent_upL n z us X Kz Ln L Fs z c (le_n z)) as (d1 & Run1 & At1).
 { rewrite skipn_all2 by lia. exact Start. }
 destruct us as [|[U st] us];[discriminate Ln|]. cbn [xFacts] in Fs. destruct Fs as (F0 & _ & _ & Fs). cbn [skipn] in At1.
 destruct (pass_fourL n X d1 U st us ltac:(fold k;lia) (linked_next k 2 U st us L) F0 At1) as (d2 & Run2 & At2).
 exists d2. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact At2].
Qed.
(* ROWS THREE AND UP, ANY LINKED LIST OF STATES *)
Theorem pass_all n z us X c :
 let k:=level n in k=z+7 -> length us=S (S z) -> linked k 1 us -> xFacts k 1 us ->
 callerState n (windowRows k z) (profile k (S z)) (amount k (S z)) X (indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (xrowsB k 1 false us X) dst.
Proof.
 intros k Kz Ln L Fs Start. destruct us as [|[U3 s3] us];[discriminate Ln|]. cbn [length] in Ln.
 pose proof L as L0. cbn [linked] in L. destruct L as (Lh & L). cbn [xFacts] in Fs. destruct Fs as (F3 & _ & _ & Fs).
 destruct (descentL n z us X c Kz ltac:(lia) L Fs Start) as (d1 & Run1 & At1).
 assert (R2:exists d2,d1 -[tm]->* d2 /\ lin3e729_inner.beforeTwo n (xrowsB k 1 false ((U3,s3)::us) X) d2).
 { cbn [xrowsB]. destruct s3 as [s|c0 Bd nx].
   - destruct F3 as (F3 & Nc). destruct s as [s|].
     + exact (lin3xu8_three.third_any n _ d1 s ltac:(fold k;lia) ltac:(intro H;rewrite H in Nc;exact (Nc eq_refl)) F3 At1).
     + exact (lin3xv4_three.third_lean n _ d1 ltac:(fold k;lia) F3 At1).
   - exact (three_site n c0 Bd nx _ _ d1 ltac:(fold k;lia) F3 (next_walk k 1 c0 us X (linked_next k 1 U3 _ us L0)) At1). }
 destruct R2 as (d2 & Run2 & At2). exists d2. exact (conj (evstep_trans _ _ _ _ Run1 Run2) At2).
Qed.
