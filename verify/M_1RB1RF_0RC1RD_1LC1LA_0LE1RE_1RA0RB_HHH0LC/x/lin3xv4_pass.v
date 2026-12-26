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
From L3 Require lin3xu8_pass lin3xv4_visit lin3xv4_link lin3xv4_state.
(* lin3xv4_pass (stage lin3xv4): THE ENTRY PASSES ROWS FOUR AND UP, each quiet, spent OR LEANING (lin3xu8_pass with the row states of lin3xv4_state; its clock frame unchanged).
   coreE : one row, any index;  descentE : rows 2 .. z+2 -> the entry reaches row three with the runs erowsB k 2 false us R. *)
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowV := lin3xu0_state.rowV.
Local Notation Fact := lin3xu0_state.Fact.
Local Notation Facts := lin3xu0_state.Facts.
Local Notation isCarry := lin3xu0_state.isCarry.
Local Notation ud := lin3xe2_rows.ud.
Local Notation md := lin3xe2_rows.md.
Local Notation estate := lin3xv4_state.estate.
Local Notation eCarry := lin3xv4_state.eCarry.
Local Notation eFact := lin3xv4_state.eFact.
Local Notation eFacts := lin3xv4_state.eFacts.
Local Notation erowB := lin3xv4_state.erowB.
Local Notation erowsB := lin3xv4_state.erowsB.
Section Core.
Variables (n i:nat).
Let k := level n.
Hypothesis K : 7<=k.
Hypothesis Ik : i+7<=k.
Let d := profile k i.
Let r := amount k i.
Theorem coreE D R c y st u m :
 md k i=m -> ud k i=u ->
 walkingVisits (dP d) (rowIn d r) m (callerState n D d r) ->
 priceStop d r m u -> readyRow d r (3+i) u m -> 9<=u ->
 (forall l,l<=thirdLength u -> lin3e583_block.routePaid d r l) ->
 (forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l) ->
 eCarry st=false -> eFact k (S (S i)) st ->
 callerState n D d r R u y c -> returnedRow d r u y [] ->
 exists dst,c -[tm]->* dst /\ callerState n D d r (erowB k (S (S i)) false st R) m [] dst.
Proof.
 intros Em Eu Walk Stop Ready U9 Route Fund Nc F Start Out. destruct st as [s|].
 - exact (lin3xu8_pass.pass_core n i K Ik D R c y s u m Em Eu Walk Stop Ready U9 Route Fund Nc F Start Out).
 - cbn [lin3xv4_state.eFact] in F. pose proof F as (Jm & _ & _ & _ & _ & Last).
   pose proof (lin3xv4_state.lean_date k (S (S i)) K ltac:(lia) (lin3xu0_row.rM k (S (S i))) F (le_n _) Last) as Ld.
   pose proof (lin3xv4_link.band _ _ _ _ _ Ld) as Bd. pose proof (lin3xv4_link.even_over _ _ _ _ _ Ld) as Ev.
   pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ld))))))) as Ov.
   change (lin3xu0_row.rD k (S (S i))) with d in Bd,Ev,Ov. change (lin3xu0_row.rR k (S (S i))) with r in Bd,Ev,Ov.
   rewrite (lin3xu0_row.up_date k i),Eu in Jm,Bd,Ev,Ov. rewrite (lin3xu0_row.up_dead k i),Em in Jm.
   destruct (lin3xv4_visit.lean_visit _ d r (3+i) u m R y c (clock_flexible _ _ _ _) Walk ltac:(lia) Ready Ov Bd Ev U9 Start Out) as (dst & Run & At).
   exists dst. split;[exact Run|]. cbn [lin3xv4_state.erowB]. unfold lin3xu0_state.lim. rewrite (lin3xu0_row.up_date k i),(lin3xu0_row.up_dead k i),Em,Eu. exact At.
Qed.
End Core.
(* ROW FOUR: the frame of lin3e767_four.fourth_only *)
Theorem fourE n R c st :
 let k:=level n in 7<=k -> eCarry st=false -> eFact k 2 st ->
 callerState n (windowRows k 0) (profile k 1) (amount k 1) R (indexAge k 0) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (erowB k 2 false st R) dst.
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
 pose proof (lin3xu8_pass.due_last _ _ _ _ Due) as Route.
 destruct (coreE n 0 K ltac:(lia) (prefix2 k) R v z st u (thirdLength y) eq_refl eq_refl Walk P
    (ready_higher k 0 _ (S a) _ _ K ltac:(lia) (fourth_facts k a E) ltac:(auto)) U9 Route Fund Nc F End Out) as (dst & Move & At).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
(* ROW 3+i: the frame of one step of lin3e767_back.ordinary_to_third *)
Theorem upE n i R c st :
 let k:=level n in 7<=k -> S i+7<=k -> eCarry st=false -> eFact k (S (S (S i))) st ->
 callerState n (windowRows k (S i)) (profile k (S (S i))) (amount k (S (S i))) R (indexAge k (S i)) [] c ->
 exists dst,c -[tm]->* dst /\ callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) (erowB k (S (S (S i))) false st R) (indexAge k i) [] dst.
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
 pose proof (lin3xu8_pass.due_last _ _ _ _ Due) as Route.
 assert (Em:md k (S i)=m) by (cbn [md];unfold indexAge;rewrite Ord;reflexivity).
 assert (Eu:ud k (S i)=u) by (unfold ud;rewrite Em;reflexivity).
 destruct (coreE n (S i) K ltac:(lia) D R v w st u m Em Eu Walk P
    (ready_higher k (S i) _ (S a) _ _ K ltac:(lia) Fs ltac:(lia)) U9 Route Pay Nc F End Out) as (dst & Move & At).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
(* ---- THE DESCENT, rows 2 .. 2+i *)
Definition noCarryE (us:list (Z*estate)) : bool := List.forallb (fun p=>negb (eCarry (snd p))) us.
Local Notation base0 := (0%Z,lin3xv4_state.Reg lin3xu0_state.Paid).
Lemma erowsB_snoc k us x R : forall j,noCarryE us=true -> erowsB k j false (us++[x]) R=erowsB k j false us (erowB k (j+length us) false (snd x) R).
Proof.
 induction us as [|[U st] us IH];intros j N.
 - destruct x as [U st]. cbn. rewrite Nat.add_0_r. reflexivity.
 - cbn [noCarryE List.forallb snd] in N. apply andb_prop in N. destruct N as (N0 & N).
   cbn [app lin3xv4_state.erowsB]. destruct (eCarry st);[discriminate N0|]. rewrite (IH (S j) N). cbn [length]. rewrite Nat.add_succ_r. reflexivity.
Qed.
Lemma factsE_nth k us : forall j i,eFacts k j us -> i<length us -> eFact k (j+i) (snd (nth i us base0)).
Proof.
 induction us as [|[U st] us IH];intros j i F L;[cbn in L;lia|].
 destruct i as [|i];cbn [lin3xv4_state.eFacts] in F.
 - rewrite Nat.add_0_r. exact (proj1 F).
 - rewrite Nat.add_succ_r. exact (IH (S j) i (proj2 (proj2 (proj2 F))) ltac:(cbn in L;lia)).
Qed.
Lemma nocarryE_nth us : forall i,noCarryE us=true -> i<length us -> eCarry (snd (nth i us base0))=false.
Proof.
 induction us as [|[U st] us IH];intros i N L;[cbn in L;lia|].
 cbn [noCarryE List.forallb snd] in N. apply andb_prop in N. destruct N as (N0 & N).
 destruct i as [|i];cbn [nth snd].
 - destruct (eCarry st);[discriminate N0|reflexivity].
 - exact (IH i N ltac:(cbn in L;lia)).
Qed.
Lemma nocarryE_firstn us : forall i,noCarryE us=true -> noCarryE (firstn i us)=true.
Proof.
 induction us as [|p us IH];intros i N;[destruct i;reflexivity|]. destruct i as [|i];[reflexivity|].
 cbn [noCarryE List.forallb firstn] in N|-*. apply andb_prop in N. destruct N as (N0 & N). rewrite N0. exact (IH i N).
Qed.
Theorem descentE n z us :
 let k:=level n in k=z+7 -> length us=S z -> noCarryE us=true -> eFacts k 2 us ->
 forall i R c,i<=z -> callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) R (indexAge k i) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (erowsB k 2 false (firstn (S i) us) R) dst.
Proof.
 intros k Kz Ln N Fs i. induction i as [|i IH];intros R c I Start.
 - rewrite (lin3xu8_pass.firstn_snoc us base0 0 ltac:(lia)). cbn [firstn app].
   pose proof (factsE_nth k us 2 0 Fs ltac:(lia)) as F. pose proof (nocarryE_nth us 0 N ltac:(lia)) as Nc.
   destruct (nth 0 us base0) as [U st]. cbn [snd] in F,Nc.
   exact (fourE n R c st ltac:(fold k;lia) Nc F Start).
 - pose proof (factsE_nth k us 2 (S i) Fs ltac:(lia)) as F1. pose proof (nocarryE_nth us (S i) N ltac:(lia)) as Nc1.
   destruct (upE n i R c _ ltac:(fold k;lia) ltac:(fold k;lia) Nc1 F1 Start) as (mid & Run & At).
   destruct (IH _ mid ltac:(lia) At) as (dst & Move & Done).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Move)|].
   rewrite (lin3xu8_pass.firstn_snoc us base0 (S i) ltac:(lia)),erowsB_snoc by exact (nocarryE_firstn us _ N).
   rewrite firstn_length,Nat.min_l by lia. exact Done.
Qed.
