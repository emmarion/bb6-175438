(* lin3xf2_free (written by work/lin3xf2/gen_rows.py): lin3xe5_free over rowChainM; the kind of each row (cut / tied) is given by s, not by j<=c *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e267_class lin3e288_reserve lin3e318_three lin3e34_tr lin3e35_kap lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e579_class lin3e583_block lin3e584_row lin3e695_drop lin3e714_train lin3e93_sweep lin3ex6_open lin3ex6_tie lin3ex6u_c_x12_guard lin3ex6u_c_x14_guard lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h48_s7 lin3h51_adm lin3h53_stack lin3h58_exit lin3h81_after lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i42_link lin3i43_rows lin3i43_size lin3i49_form lin3v20_mid lin3w03_size lin3w09_cut lin3w10_size lin3x12_guard lin3x14_guard lin3x20_guard.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route lin3h58_exit.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation firstL := lin3h48_s7.firstL.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation farT := lin3h81_after.farT.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation cutsV := lin3i36_visit.cutsV.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation callV := lin3i36_line.callV.
Local Notation callG := lin3i36_line.callG.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation lam3 := lin3e39_inst.lam3.
Local Notation kap3K := lin3e39_inst.kap3K.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation compatible := lin3e579_class.compatible.
Local Notation rapid := lin3e318_three.rapid.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Unset Lia Cache.
Unset Nia Cache.
Local Notation ldat := lin3e41_tow.ldat.
Local Notation cutFields := lin3i38_kept.cutFields.
From L3 Require Import lin3ex6u_y01h_orbit lin3xf2_orbit.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation freeG := lin3x12_guard.freeG.
Local Notation free2G := lin3x14_guard.free2G.
Local Notation cutFront := lin3x12_guard.cutFront.
Local Notation tieFront3 := lin3x20_guard.tieFront3.
Local Opaque lin3e39_inst.lamT Z.pow.
Local Open Scope Z_scope.
From L3 Require lin3xe5_rows lin3xe5_guard lin3xf2_rows.
From L3 Require Import lin3ex6u_y01h_free.
Local Open Scope nat_scope.
(* the front after each row, with the kind of a row (true = cut, false = tied) given by s *)
Definition frontAtM (s:nat->bool) (qf:nat->nat) (j:nat) (fr:lin3f27_link.front) : lin3f27_link.front := if s j then cutFront (qf j) else tieFront3 (qf j) fr.
Fixpoint frontsM (s:nat->bool) (qf:nat->nat) (i a:nat) (fr:lin3f27_link.front) : list lin3i42_link.gfront :=
 match a with O => [] | S a' => let f:=frontAtM s qf i fr in (f,3)::frontsM s qf (S i) a' f end.
Fixpoint lastM (s:nat->bool) (qf:nat->nat) (i a:nat) (fr:lin3f27_link.front) : lin3f27_link.front :=
 match a with O => fr | S a' => lastM s qf (S i) a' (frontAtM s qf i fr) end.
Lemma fronts_lastM s qf a : forall i fr, List.last (frontsM s qf i a fr) (fr,3)=(lastM s qf i a fr,3).
Proof.
 induction a as [|a IH];intros i fr;[reflexivity|]. cbn [frontsM lastM]. cbv zeta. specialize (IH (S i) (frontAtM s qf i fr)).
 rewrite <-IH. destruct (frontsM s qf (S i) a (frontAtM s qf i fr)) as [|x l] eqn:E;[reflexivity|].
 exact (last_def _ l x (fr,3) (frontAtM s qf i fr,3)).
Qed.
Lemma last_same s c qf a : forall i fr, (forall j,i<=j<i+a -> s j=(j<=?c)) -> lastM s qf i a fr=lastF c qf i a fr.
Proof.
 induction a as [|a IH];intros i fr H;[reflexivity|]. cbn [lastM lastF]. unfold frontAtM,frontAt. rewrite (H i ltac:(clear;lia)). apply IH. intros j J. apply H. clear - J. lia.
Qed.
Definition allFrontsM (s:nat->bool) (M q2:nat) (qf:nat->nat) : list lin3i42_link.gfront := (cutFront q2,3)::frontsM s qf 0 (S M) (cutFront q2).
Definition kindsOK (s:nat->bool) (M h2x:nat) (Hf qf:nat->nat) : Prop := forall j,j<=M -> if s j then dt Hf qf j<Mf h2x Hf j else dt Hf qf j=Mf h2x Hf j.
Section Free.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Local Notation cutj := (cutRow n h2x Hf qf).
Local Notation wordj := (wordC n h2x Hf qf).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : lin3xf2_rows.rowChainM M m h2x q2 c Hf qf.
Hypothesis Nm : lin3xe5_rows.rowNums1 ka M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Local Notation twoR := (lin3ex6u_y01h_free.twoR n m h2x q2).
Local Notation allRows := (lin3ex6u_y01h_free.allRows n M m h2x q2 Hf qf).
Variable sk : nat->bool.
Hypothesis Ks : kindsOK sk M h2x Hf qf.
Local Notation allFronts := (allFrontsM sk M q2 qf).
Lemma cM : c<M. Proof. exact (proj1 (proj2 (proj2 Ch))). Qed.
Lemma word_len a : forall i, length (wordj i a)=a.
Proof. induction a as [|a IH];intro i;[reflexivity|]. cbn [wordC length]. rewrite IH. reflexivity. Qed.
Theorem count_all : length allRows=2+M. Proof. unfold allRows. cbn [length]. rewrite word_len. reflexivity. Qed.
Lemma word_app a : forall i b, wordj i (a+b)=wordj i a++wordj (i+a) b.
Proof.
 induction a as [|a IH];intros i b;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add wordC app]. rewrite (IH (S i) b). replace (S i+a) with (i+S a) by (clear;lia). reflexivity.
Qed.
Lemma tieC_step d r h l q qs k (X:nat) : lin3i37_bridge.tcnt l qs=k -> h+k=X ->
 lin3v20_mid.tieC ((d,r,h)::l) (q::qs)=(d,r,thirdDate X+q,thirdDate X+q,cutFields d r X q)::lin3v20_mid.tieC l qs.
Proof. intros <- <-. reflexivity. Qed.
Lemma tie_row i : c<i<=M -> cutj i=(ds i,bT i,thirdDate (Hf i)+qf i,thirdDate (Hf i)+qf i,cutFields (ds i) (bT i) (Hf i) (qf i)).
Proof.
 intro H. destruct i as [|i];[exfalso;clear - H;lia|]. unfold cutRow. cbn [lin3ex6u_y01h_rows.Mf]. rewrite (proj1 Ti i ltac:(clear - H;lia)). reflexivity.
Qed.
Lemma tie_words a : forall i, i+a=M -> c<i -> lin3v20_mid.tieC (ten i (S a)) (qsj i (S a))=wordj i (S a).
Proof.
 induction a as [|a IH];intros i Ei Ci.
 - assert (i=M) by (clear - Ei;lia). subst i. cbn [lin3i37_inst.rowsTen qsL wordC].
   assert (E0:13*4^0-3+0=Hf M) by (rewrite (proj1 (proj2 Ti));reflexivity).
   rewrite (tieC_step _ _ _ [] _ [] 0 (Hf M) eq_refl E0). rewrite (tie_row M (conj Ci (le_n _))). reflexivity.
 - pose proof (tie_count n M c Hf qf Ti a (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(proj1 Ti i ltac:(clear - Ei Ci;lia)) in E.
   change (ten i (S (S a))) with ((ds i,bT i,13*4^(S a)-3)::ten (S i) (S a)). change (qsj i (S (S a))) with (qf i::qsj (S i) (S a)).
   rewrite (tieC_step _ _ _ _ _ _ _ (Hf i) eq_refl E),(IH (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)).
   change (wordj i (S (S a))) with (cutj i::wordj (S i) (S a)). rewrite (tie_row i ltac:(clear - Ei Ci;lia)). reflexivity.
Qed.
Theorem shape_all wz : lin3v20_mid.midRows (ltAll n M c) (qsAll M c qf) (wsAll n m h2x q2 c Hf qf) wz -> wz=allRows.
Proof.
 pose proof cM as CM. intros (E & _). rewrite E. unfold ltAll,qsAll,wsAll,allRows.
 replace (M-c) with (S (M-S c)) by (clear - CM;lia). rewrite (tie_words (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)).
 replace (S M) with (S c+S (M-S c)) by (clear - CM;lia). rewrite word_app. reflexivity.
Qed.
Lemma pnx_z a b : b=Pnx a -> Z.of_nat b=(4*Z.of_nat a+8)%Z. Proof. intros ->. unfold Pnx. lia. Qed.
Lemma up_z : Z.of_nat up=(8*Z.of_nat (P0K ka)+16)%Z.
Proof. rewrite (lin3i43_size.up_eq ka). generalize (P0K ka). clear. intros. lia. Qed.
Lemma size_two : Z.of_nat (dP d2)=sizeZ (Z.of_nat (P0K ka)) 0.
Proof. rewrite (pnx_z up (dP d2) (eq_sym (below_two n))),up_z. reflexivity. Qed.
Lemma size_row j : j<=196+ka -> Z.of_nat (dP (ds j))=sizeZ (Z.of_nat (P0K ka)) (S j).
Proof.
 induction j as [|j IH];intro J.
 - rewrite (pnx_z (dP d2) _ (proj1 (chain_two n K))),size_two. reflexivity.
 - rewrite (pnx_z (dP (ds j)) _ (eq_sym (size n K j ltac:(clear - J;lia)))),(IH ltac:(clear - J;lia)). reflexivity.
Qed.
Lemma grow_cons d r u mm v ws : rowsGrow ((d,r,u,mm,v)::ws)=rowGrow d r u mm+rowsGrow ws. Proof. reflexivity. Qed.
Lemma grow_one d r u mm : u<=mm -> (Z.of_nat (rowGrow d r u mm)<=growB (Z.of_nat u) (Z.of_nat mm) (Z.of_nat (dP d)))%Z.
Proof. intro H. apply lin3w10_size.grow_int;[exact H|clear;lia|apply Z.le_refl]. Qed.
Lemma date_le j : j<=M -> dt Hf qf j<=Mj j.
Proof.
 exact (proj1 (proj2 Ch) j).
Qed.
Lemma grow_words a : forall i, i+a<=S M ->
 (Z.of_nat (rowsGrow (wordj i a))<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)) i a)%Z.
Proof.
 induction a as [|a IH];intros i Ei;[apply Z.le_refl|].
 cbn [wordC growS]. unfold cutRow at 1. rewrite grow_cons,Nat2Z.inj_add.
 apply Z.add_le_mono;[|exact (IH (S i) ltac:(clear - Ei;lia))].
 rewrite <-(size_row i ltac:(clear - Ei EM K;lia)). exact (grow_one _ _ _ _ (date_le i ltac:(clear - Ei;lia))).
Qed.
Local Notation T := (dP (lin3e584_row.profile (level n) M)).
Lemma top_row : T=dP (ds (S M)). Proof. rewrite row_profile. reflexivity. Qed.
Section Growth.
Variables CR QL : nat.
Local Notation rootG := (rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QL)).
Hypothesis Late : CR<S QL.
Hypothesis Gz : growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QL) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Theorem grow_all : rowsGrow allRows+rootG<=8*T.
Proof.
 apply Nat2Z.inj_le. unfold allRows,twoR. rewrite grow_cons,!Nat2Z.inj_add,Nat2Z.inj_mul,top_row,(size_row (S M) ltac:(clear - EM K;lia)).
 pose proof (grow_words (S M) 0 (le_n _)) as A.
 pose proof (grow_one d2 amK (dt2 h2x q2) (S m) (Nat.lt_le_incl _ _ (Nat.lt_lt_succ_r _ _ (proj1 Ch)))) as B. rewrite size_two in B.
 pose proof (grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QL) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with up in C. rewrite up_z in C.
 change (thirdDate h2x+q2) with (dt2 h2x q2). pose proof Gz as G. unfold growthZ in G. rewrite Nat2Z.inj_succ,<-Z.add_1_r in B,C.
 change (Z.of_nat 8) with 8%Z. revert A B C G.
 generalize (rowsGrow (wordj 0 (S M))) (rowGrow d2 amK (dt2 h2x q2) (S m)) rootG. intros a b g.
 generalize (growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+1) (sizeZ (Z.of_nat (P0K ka)) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat QL+1) (8*Z.of_nat (P0K ka)+16)) (sizeZ (Z.of_nat (P0K ka)) (S (S M))). clear. intros. lia.
Qed.
Lemma grow_in d r u mm v ws : List.In (d,r,u,mm,v) ws -> rowGrow d r u mm<=rowsGrow ws.
Proof.
 induction ws as [|[[[[a b] e] g] f] ws IH];intro H;[destruct H|]. rewrite grow_cons. destruct H as [E|H].
 - injection E as -> -> -> -> _. apply Nat.le_add_r.
 - pose proof (IH H) as L. clear - L. lia.
Qed.
Lemma window d g : up<=dP d -> Pnx (dP d)<=T -> g<=rowsGrow allRows -> Pnx (dP d)+39+g+4<=lin3e714_train.limit (dP d).
Proof.
 intros A B G. assert (EZ:exists z,M=S z) by (exists (M-1);clear - EM K;lia). destruct EZ as (z & EZ).
 pose proof (lin3w03_size.limit_up ka z ltac:(clear - EM EZ;lia)) as L. rewrite <-EZ in L. pose proof (lin3i49_form.limit_mono up (dP d) A) as Lm. pose proof grow_all as Gr.
 pose proof up_z as U.
 revert L Lm Gr B G U A. generalize (lin3e714_train.limit up) (lin3e714_train.limit (dP d)) (rowsGrow allRows) rootG T up (P0K ka).
 unfold Pnx. generalize (dP d). clear. intros. lia.
Qed.
Lemma low_row j : j<=196+ka -> up<=dP (ds j).
Proof.
 induction j as [|j IH];intro J.
 - rewrite (proj1 (chain_two n K) : dP (ds 0)=Pnx (dP d2)),<-(below_two n). unfold Pnx. generalize up. clear. intros. lia.
 - specialize (IH ltac:(clear - J;lia)). rewrite <-(size n K j ltac:(clear - J;lia)). unfold Pnx. clear - IH. lia.
Qed.
Lemma high_row i : forall j, j+i=M -> Pnx (dP (ds j))<=T.
Proof.
 rewrite top_row. induction i as [|i IH];intros j E.
 - assert (j=M) by (clear - E;lia). subst j. rewrite (size n K M ltac:(clear - EM K;lia)). apply le_n.
 - specialize (IH (S j) ltac:(clear - E;lia)). rewrite (size n K j ltac:(clear - E EM K;lia)). unfold Pnx in IH. clear - IH. lia.
Qed.
Lemma win_row j g : j<=M -> g<=rowsGrow allRows -> Pnx (dP (ds j))+39+g+4<=lin3e714_train.limit (dP (ds j)).
Proof.
 intros J G. apply window;[exact (low_row j ltac:(clear - J EM K;lia))|exact (high_row (M-j) j ltac:(clear - J;lia))|exact G].
Qed.
Lemma half_two u : 4<=u -> u/2-2+2<=u/2.
Proof. intro H. pose proof (Nat.div_le_mono 4 u 2 ltac:(discriminate) H) as X. change (4/2) with 2 in X. clear - X. lia. Qed.
Lemma free_two mg fr : (1<=mg<=1073000000)%Z -> freeG mg d2 amK (thirdDate h2x+q2) (S m) (cutFields d2 amK h2x q2) (fr,3) (cutFront q2,3).
Proof.
 intro Mg. destruct (two_late n M m h2x q2 c Hf qf Ch Sz) as [Big Lt]. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 pose proof (proj1 (k7 n K)) as K7.
 pose proof (lin3xf2_rows.base_two n m K Lim) as B. rewrite lam3_T,(kap3K_T ka) in B.
 destruct (lin3xf2_rows.first_two1 n M m h2x q2 c Hf qf K Nm) as (jT & J1 & Fi).
 refine (lin3xe5_guard.cut_free1 ka 1 d2 _ _ h2x q2 K7 El Ek Ep (rect_u n M m h2x q2 c Hf qf K Lim Ch Nm) (S m) jT _ mg fr ltac:(clear - K;lia) (proj1 Sz)
  (two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (compatible_two n K)
  (age_all ka d2 1 _ _ (two_size n K) Big) (toll_u n M m h2x q2 c Hf qf K Lim Nm) (Nat.lt_lt_succ_r _ _ Lt) _ J1 B Fi _ Mg).
 - replace (S m-1) with m by (clear;lia). exact (lin3xf2_rows.under_two n M m h2x q2 c Hf qf K Lim Ch Nm).
 - unfold thirdDate. clear - Big K. lia.
Qed.
Lemma free_cut mg fr j : (1<=mg<=1073000000)%Z -> j<=c -> dt Hf qf j<Mj j ->
 freeG mg (ds j) (bT j) (thirdDate (Hf j)+qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3) (cutFront (qf j),3).
Proof.
 intros Mg J Lt. pose proof cM as CM. assert (JM:j<=M) by (clear - J CM;lia).
 destruct (late n M m h2x q2 c Hf qf Ch Sz j J) as [Big _]. destruct (lin3xf2_rows.coords n j) as (El & Ek & Ep). destruct (facts_row n M K EM j JM) as (_ & Ra & Li & Co & Dh).
 pose proof (proj1 (k7 n K)) as K7. pose proof (rect n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j JM) as R. pose proof (lin3xf2_rows.row_base n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j JM) as B.
 pose proof (tolls_u n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j J) as Tl. pose proof (lin3xf2_rows.unders n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j J) as Un.
 destruct (lin3xf2_rows.firsts1 n M m h2x q2 c Hf qf K Nm j J) as (jT & J1 & Fi).
 rewrite (lin3i27_grow.baseT_low n d2 ds j) in B,Tl,Un |- *.
 refine (lin3xe5_guard.cut_free1 ka (S (S j)) (ds j) _ _ (Hf j) (qf j) K7 El Ek Ep R (Mj j) jT _ mg fr ltac:(clear - JM EM;lia) (proj1 (proj2 Sz) j)
  Ra Li Co (age_all ka _ _ _ _ Dh Big) Tl Lt Un J1 B Fi _ Mg).
 - unfold thirdDate. clear - Big K JM EM. lia.
Qed.
Lemma tie_two mg fr j : (1<=mg<=1073000000)%Z -> j<=M ->
 free2G mg (ds j) (bT j) (thirdDate (Hf j)+qf j) (thirdDate (Hf j)+qf j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3) (tieFront3 (qf j) fr,3).
Proof.
 intros Mg J. destruct (lin3xf2_rows.coords n j) as (El & Ek & Ep). pose proof (rect n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j J) as R.
 rewrite (lin3i27_grow.baseT_low n d2 ds j).
 exact (lin3ex6_tie.tie_free3 ka (S (S j)) (ds j) _ _ (Hf j) (qf j) (proj1 (k7 n K)) El Ek Ep R (proj1 (proj2 Sz) j) mg fr Mg).
Qed.
Lemma word_in a : forall i j, i<=j<i+a -> List.In (cutj j) (wordj i a).
Proof.
 induction a as [|a IH];intros i j H;[exfalso;clear - H;lia|]. cbn [wordC]. destruct (Nat.eq_dec i j) as [->|N];[left;reflexivity|].
 right. apply IH. clear - H N. lia.
Qed.
Hypothesis Hcap : (Z.of_nat ka<=1072000000)%Z.
Lemma rows_words a : forall i mg fr P, i+a=S M -> P=dP (ds i) -> (1<=mg)%Z -> (mg+Z.of_nat a<=1073000000)%Z ->
 lin3w03_size.rowsAll2 mg P (fr,3) (wordj i a) (frontsM sk qf i a fr).
Proof.
 induction a as [|a IH];intros i mg fr P Ei EP M1 M2;[exact I|].
 assert (JM:i<=M) by (clear - Ei;lia). assert (Mg:(1<=mg<=1073000000)%Z) by (clear - M1 M2;lia).
 cbn [wordC frontsM]. cbv zeta. unfold cutRow at 1.
 apply lin3ex6u_c_x14_guard.all_cons;[exact (eq_sym EP)| |].
 - unfold frontAtM. pose proof (Ks i JM) as Si. destruct (sk i).
   + assert (E:i<=c).
     { destruct (Nat.le_gt_cases i c) as [E|E];[exact E|exfalso]. destruct i as [|i];[clear - E;lia|]. cbn [lin3ex6u_y01h_rows.Mf] in Si.
       rewrite (proj1 Ti i ltac:(clear - E JM;lia)) in Si. exact (Nat.lt_irrefl _ Si). }
     apply lin3x14_guard.free_two;[|exact (free_cut mg fr i Mg E Si)].
     apply win_row;[exact JM|]. refine (grow_in _ _ _ _ (cutFields (ds i) (bT i) (Hf i) (qf i)) _ _). right. exact (word_in (S M) 0 i ltac:(clear - JM;lia)).
   + rewrite <-Si. exact (tie_two mg fr i Mg JM).
 - destruct a as [|a];[exact I|]. rewrite EP. apply IH;[clear - Ei;lia|exact (size n K i ltac:(clear - Ei EM K;lia))|clear - M1;lia|clear - M2;lia].
Qed.
Theorem rows_all f0 : lin3w03_size.rowsAll2 10 (Pnx up) (f0,3) allRows allFronts.
Proof.
 unfold allRows,allFrontsM,twoR. apply lin3ex6u_c_x14_guard.all_cons;[exact (eq_sym (below_two n))| |].
 - apply lin3x14_guard.free_two;[|exact (free_two 10 f0 ltac:(clear;lia))]. apply window.
   + rewrite <-(below_two n). unfold Pnx. generalize up. clear. intros. lia.
   + rewrite <-(proj1 (chain_two n K) : dP (ds 0)=Pnx (dP d2)). pose proof (high_row M 0 eq_refl) as H. unfold Pnx in H. clear - H. lia.
   + apply (grow_in _ _ _ _ (cutFields d2 amK h2x q2)). left. reflexivity.
 - rewrite (below_two n). apply rows_words;[reflexivity|exact (eq_sym (proj1 (chain_two n K)))|clear;lia|clear - EM Hcap;lia].
Qed.
End Growth.
Theorem last_all f0 : List.last allFronts f0=(lastM sk qf 0 (S M) (cutFront q2),3).
Proof.
 unfold allFrontsM. rewrite <-(fronts_lastM sk qf (S M) 0 (cutFront q2)).
 cbn [frontsM]. cbv zeta. exact (last_def _ _ _ f0 (cutFront q2,3)).
Qed.
End Free.
