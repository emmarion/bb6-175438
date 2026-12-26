
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e267_class lin3e288_reserve lin3e318_three lin3e34_tr lin3e35_kap lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e579_class lin3e583_block lin3e584_row lin3e695_drop lin3e714_train lin3e93_sweep lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_line lin3h32_rows lin3h36_four lin3h40_route lin3h42_rect lin3h51_adm lin3h53_stack lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i43_rows lin3i43_size lin3i49_form lin3v20_mid lin3w03_size lin3w09_cut lin3w10_size lin3w36_row lin3x12_guard lin3x14_guard lin3x20_guard lin3x34_c_x12_guard lin3x34_c_x14_guard lin3x34_cap lin3xb7_link lin3xb7_orbit lin3xb7_rows lin3xb7_two lin3y01h_cap lin3y01h_free lin3y01h_orbit lin3y01h_rows.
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
From L3 Require Import lin3h36_four lin3h42_rect lin3h51_adm lin3h40_route .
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
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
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
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation cutFields := lin3i38_kept.cutFields.
From L3 Require Import lin3y01h_cap lin3y01h_orbit.
Local Notation liftsAt ka := (lin3x34_cap.anyLifts ka).
Local Notation dt := lin3y01h_rows.dt.
Local Notation dt2 := lin3y01h_rows.dt2.
Local Notation Mf := lin3y01h_rows.Mf.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation freeG := lin3x12_guard.freeG.
Local Notation free2G := lin3x14_guard.free2G.
Local Notation cutFront := lin3x12_guard.cutFront.
Local Notation tieFront3 := lin3x20_guard.tieFront3.
Local Opaque lin3e39_inst.lamT Z.pow.
From L3 Require Import lin3xb7_orbit lin3y01h_free.
Local Notation bump := lin3i38_root.bump.
Local Notation x2 h := (S (lin3e565_seed.thirdDate h)).
Local Notation FV := lin3f27_link.FV.
Definition growthX (X:Z) (M:nat) (CR QL m u2:Z) (du dm:nat->Z) : Prop :=
 (growB CR (QL+1) (8*X+16)+(growB (u2+1) (m+2) (sizeZ X 0)+growS X du dm 0 (S M))<=8*sizeZ X (S (S M)))%Z.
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
Hypothesis K : 9<=ka<=lineCap.
Hypothesis EM : ka=M+6.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : lin3y01h_rows.rowChain M m h2x q2 c Hf qf.
Hypothesis Nm : lin3xb7_rows.rowNums ka M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Q0 : q2=0.
Hypothesis Lt2 : S (thirdDate h2x)<m.
Definition twoX : lin3f27_fold.rowD := (d2,amK,x2 h2x,S (S m),lin3w36_row.crossOf d2 amK (lin3e565_seed.thirdDate h2x)).
Definition restX : list lin3f27_fold.rowD := wordj 0 (S M).
Definition allX : list lin3f27_fold.rowD := twoX::restX.
Lemma cM : c<M. Proof. exact (proj2 (proj2 (proj2 (proj2 Ch)))). Qed.
Lemma word_len a : forall i, length (wordj i a)=a.
Proof. induction a as [|a IH];intro i;[reflexivity|]. cbn [wordC length]. rewrite IH. reflexivity. Qed.
Theorem count_all : length allX=2+M. Proof. unfold allX,restX. cbn [length]. rewrite word_len. reflexivity. Qed.
Lemma word_app a : forall i b, wordj i (a+b)=wordj i a++wordj (i+a) b.
Proof.
 induction a as [|a IH];intros i b;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add wordC app]. rewrite (IH (S i) b). replace (S i+a) with (i+S a) by (clear;lia). reflexivity.
Qed.
Lemma tieC_step d r h l q qs k (X:nat) : lin3i37_bridge.tcnt l qs=k -> h+k=X ->
 lin3v20_mid.tieC ((d,r,h)::l) (q::qs)=(d,r,thirdDate X+q,thirdDate X+q,cutFields d r X q)::lin3v20_mid.tieC l qs.
Proof. intros <- <-. reflexivity. Qed.
Lemma tie_row i : c<i<=M -> cutj i=(ds i,bT i,thirdDate (Hf i)+qf i,thirdDate (Hf i)+qf i,cutFields (ds i) (bT i) (Hf i) (qf i)).
Proof.
 intro H. destruct i as [|i];[exfalso;clear - H;lia|]. unfold cutRow. cbn [lin3y01h_rows.Mf]. rewrite (proj1 Ti i ltac:(clear - H;lia)). reflexivity.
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
Theorem shape_all wz : lin3v20_mid.midRows (ltAll n M c) (qsAll M c qf) (bump (wsX n m h2x c Hf qf)) wz -> wz=allX.
Proof.
 pose proof cM as CM. intros (E & _). rewrite E. unfold ltAll,qsAll,wsX,allX,restX,twoX.
 replace (M-c) with (S (M-S c)) by (clear - CM;lia). rewrite (tie_words (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)).
 replace (S M) with (S c+S (M-S c)) by (clear - CM;lia). rewrite word_app. reflexivity.
Qed.
Lemma pnx_z a b : b=Pnx a -> Z.of_nat b=(4*Z.of_nat a+8)%Z. Proof. intros ->. unfold Pnx. lia. Qed.
Lemma up_z : Z.of_nat up=(8*Z.of_nat (P0K ka)+16)%Z.
Proof. rewrite (lin3i43_size.up_eq ka). generalize (P0K ka). clear. intros. lia. Qed.
Lemma size_two : Z.of_nat (dP d2)=sizeZ (Z.of_nat (P0K ka)) 0.
Proof. rewrite (pnx_z up (dP d2) (eq_sym (below_two n))),up_z. reflexivity. Qed.
Lemma size_row j : j<=196 -> Z.of_nat (dP (ds j))=sizeZ (Z.of_nat (P0K ka)) (S j).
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
 intro J. destruct j as [|i];[exact (Nat.lt_le_incl _ _ (proj1 (proj2 Ch)))|]. exact (proj1 (proj2 (proj2 Ch)) i J).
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
Hypothesis Gz : growthX (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QL) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Theorem grow_all : rowsGrow allX+rootG<=8*T.
Proof.
 apply Nat2Z.inj_le. unfold allX,restX,twoX. rewrite grow_cons,!Nat2Z.inj_add,Nat2Z.inj_mul,top_row,(size_row (S M) ltac:(clear - EM K;lia)).
 pose proof (grow_words (S M) 0 (le_n _)) as A.
 assert (Dt:Z.of_nat (dt2 h2x q2)=Z.of_nat (thirdDate h2x)) by (rewrite (dt0 h2x q2 Q0);reflexivity).
 pose proof (grow_one d2 amK (x2 h2x) (S (S m)) ltac:(clear - Lt2;lia)) as B. rewrite size_two in B.
 pose proof (grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QL) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with up in C. rewrite up_z in C.
 pose proof Gz as G. unfold growthX in G. rewrite Dt in G. rewrite !Nat2Z.inj_succ in B. rewrite Nat2Z.inj_succ,<-Z.add_1_r in C.
 replace (Z.succ (Z.of_nat (thirdDate h2x))) with (Z.of_nat (thirdDate h2x)+1)%Z in B by (clear;lia). replace (Z.succ (Z.succ (Z.of_nat m))) with (Z.of_nat m+2)%Z in B by (clear;lia).
 change (Z.of_nat 8) with 8%Z. revert A B C G.
 generalize (rowsGrow (wordj 0 (S M))) (rowGrow d2 amK (x2 h2x) (S (S m))) rootG. intros a b g.
 generalize (growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (thirdDate h2x)+1) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat QL+1) (8*Z.of_nat (P0K ka)+16)) (sizeZ (Z.of_nat (P0K ka)) (S (S M))). clear. intros. lia.
Qed.
Lemma grow_in d r u mm v ws : List.In (d,r,u,mm,v) ws -> rowGrow d r u mm<=rowsGrow ws.
Proof.
 induction ws as [|[[[[a b] e] g] f] ws IH];intro H;[destruct H|]. rewrite grow_cons. destruct H as [E|H].
 - injection E as -> -> -> -> _. apply Nat.le_add_r.
 - pose proof (IH H) as L. clear - L. lia.
Qed.
Lemma window d g : up<=dP d -> Pnx (dP d)<=T -> g<=rowsGrow allX -> Pnx (dP d)+39+g+4<=lin3e714_train.limit (dP d).
Proof.
 intros A B G. assert (EZ:exists z,M=S z) by (exists (M-1);clear - EM K;lia). destruct EZ as (z & EZ).
 pose proof (lin3w03_size.limit_up ka z ltac:(clear - EM EZ;lia)) as L. rewrite <-EZ in L. pose proof (lin3i49_form.limit_mono up (dP d) A) as Lm. pose proof grow_all as Gr.
 pose proof up_z as U.
 revert L Lm Gr B G U A. generalize (lin3e714_train.limit up) (lin3e714_train.limit (dP d)) (rowsGrow allX) rootG T up (P0K ka).
 unfold Pnx. generalize (dP d). clear. intros. lia.
Qed.
Lemma low_row j : j<=196 -> up<=dP (ds j).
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
Lemma win_row j g : j<=M -> g<=rowsGrow allX -> Pnx (dP (ds j))+39+g+4<=lin3e714_train.limit (dP (ds j)).
Proof.
 intros J G. apply window;[exact (low_row j ltac:(clear - J EM K;lia))|exact (high_row (M-j) j ltac:(clear - J;lia))|exact G].
Qed.
Lemma half_two u : 4<=u -> u/2-2+2<=u/2.
Proof. intro H. pose proof (Nat.div_le_mono 4 u 2 ltac:(discriminate) H) as X. change (4/2) with 2 in X. clear - X. lia. Qed.
Lemma free_cut mg fr j : (1<=mg<=1000)%Z -> j<=c ->
 freeG mg (ds j) (bT j) (thirdDate (Hf j)+qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3) (cutFront (qf j),3).
Proof.
 intros Mg J. pose proof cM as CM. assert (JM:j<=M) by (clear - J CM;lia).
 destruct (late M m h2x q2 c Hf qf Ch Sz j J) as [Big Lt]. destruct (lin3y01h_rows.coords n j) as (El & Ek & Ep). destruct (facts_row n M K EM j JM) as (_ & Ra & Li & Co & Dh).
 pose proof (proj1 (k7 n K)) as K7. pose proof (rect n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j JM) as R. pose proof (lin3xb7_rows.row_base n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j JM) as B.
 pose proof (tolls_u n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j J) as Tl. pose proof (lin3xb7_rows.unders n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j J) as Un.
 pose proof (lin3xb7_rows.firsts n M m h2x q2 c Hf qf K Nm j J) as Fi.
 rewrite (lin3i27_grow.baseT_low n d2 ds j) in B,Tl,Un |- *.
 refine (lin3x34_c_x12_guard.cut_free ka (S (S j)) (ds j) _ _ (Hf j) (qf j) K7 El Ek Ep R (Mj j) ((thirdDate (Hf j)+qf j)/2-2) _ mg fr ltac:(clear - JM EM;lia) (proj1 (proj2 Sz) j)
  Ra Li Co (age_all _ _ _ _ Dh Big) Tl Lt Un (half_two _ _) B Fi _ Mg).
 - unfold thirdDate. clear. lia.
 - unfold thirdDate. clear - Big K JM EM. lia.
Qed.
Lemma tie_two mg fr j : (1<=mg<=1000)%Z -> c<j<=M ->
 free2G mg (ds j) (bT j) (thirdDate (Hf j)+qf j) (thirdDate (Hf j)+qf j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3) (tieFront3 (qf j) fr,3).
Proof.
 intros Mg J. destruct (lin3y01h_rows.coords n j) as (El & Ek & Ep). pose proof (rect n M m h2x q2 c Hf qf K EM Lf Lim Ch Nm j (proj2 J)) as R.
 rewrite (lin3i27_grow.baseT_low n d2 ds j).
 exact (lin3x20_guard.tie_free3 ka (S (S j)) (ds j) _ _ (Hf j) (qf j) (proj1 (k7 n K)) El Ek Ep R (proj1 (proj2 Sz) j) mg fr Mg).
Qed.
Lemma word_in a : forall i j, i<=j<i+a -> List.In (cutj j) (wordj i a).
Proof.
 induction a as [|a IH];intros i j H;[exfalso;clear - H;lia|]. cbn [wordC]. destruct (Nat.eq_dec i j) as [->|N];[left;reflexivity|].
 right. apply IH. clear - H N. lia.
Qed.
Lemma rows_words a : forall i mg fr P, i+a=S M -> P=dP (ds i) -> (1<=mg)%Z -> (mg+Z.of_nat a<=1000)%Z ->
 lin3w03_size.rowsAll2 mg P (fr,3) (wordj i a) (frontsF c qf i a fr).
Proof.
 induction a as [|a IH];intros i mg fr P Ei EP M1 M2;[exact I|].
 assert (JM:i<=M) by (clear - Ei;lia). assert (Mg:(1<=mg<=1000)%Z) by (clear - M1 M2;lia).
 cbn [wordC frontsF]. cbv zeta. unfold cutRow at 1.
 apply lin3x34_c_x14_guard.all_cons;[exact (eq_sym EP)| |].
 - unfold frontAt. destruct (i<=?c) eqn:E.
   + apply Nat.leb_le in E. apply lin3x14_guard.free_two;[|exact (free_cut mg fr i Mg E)].
     apply win_row;[exact JM|]. refine (grow_in _ _ _ _ (cutFields (ds i) (bT i) (Hf i) (qf i)) _ _). right. exact (word_in (S M) 0 i ltac:(clear - JM;lia)).
   + apply Nat.leb_gt in E. pose proof (tie_row i (conj E JM)) as X. unfold cutRow in X. injection X as X. rewrite X. exact (tie_two mg fr i Mg (conj E JM)).
 - destruct a as [|a];[exact I|]. rewrite EP. apply IH;[clear - Ei;lia|exact (size n K i ltac:(clear - Ei EM K;lia))|clear - M1;lia|clear - M2;lia].
Qed.
Theorem link_all fr lo hi : fr<>FV -> lin3f27_fold.liftP (length allX) (Pnx up)+39<=lo -> hi+rowsGrow allX+4<=lin3e714_train.limit (Pnx up) ->
 lin3xb7_link.linkOK 10 (Pnx up) (fr,3) (lastF c qf 0 (S M) FV,3) lo hi allX.
Proof.
 intros Nf Lo Hi. pose proof (proj1 (k7 n K)) as K7. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 pose proof (two_rect n M m h2x q2 c Hf qf K Lim Ch Nm Q0) as R.
 pose proof (rows_words (S M) 0 11 FV (Pnx (dP d2)) eq_refl (eq_sym (proj1 (chain_two n K))) ltac:(clear;lia) ltac:(clear - EM K;lia)) as Fr.
 unfold allX in Lo,Hi |- *. unfold twoX in Hi |- *. rewrite grow_cons in Hi. cbn [length lin3f27_fold.liftP] in Lo. fold restX in Fr.
 rewrite (below_two n) in Lo,Hi |- *.
 pose proof (lin3i49_form.lift_le (length restX) (Pnx (dP d2))) as Le.
 pose proof (lin3i49_form.limit_mono (dP d2) (Pnx (dP d2)) ltac:(unfold Pnx;clear;lia)) as Lm.
 apply (lin3xb7_link.link_zero 10 d2 amK (x2 h2x) (S m)).
 - refine (lin3xb7_two.two_guard ka 1 d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x m (x2 h2x/2-2) K7 ltac:(clear - K;lia) El Ek Ep R (two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (compatible_two n K) (two_money n)
     (two_age n M m h2x q2 c Hf qf K Ch Sz) (two_big n M m h2x q2 c Hf qf K Ch Sz) Lt2 (two_cap n M m h2x q2 c Hf qf K Lim Ch Nm Q0) (two_toll n M m h2x q2 c Hf qf K Lim Ch Nm Q0) (two_first n M m h2x q2 c Hf qf K Lim Ch Nm Q0) (lin3xb7_rows.under_two n M m h2x q2 c Hf qf K Lim Ch Nm) (lin3xb7_rows.top_two n M m h2x q2 c Hf qf K Lim Ch Nm) 10 fr _ _ ltac:(clear;lia) Nf _ _).
   + clear - Lo Le. lia.
   + clear - Hi. lia.
 - rewrite (proj2 (lin3xb7_two.slot_two ka 1 d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x K7 El Ek Ep R (two_money n) (two_cap n M m h2x q2 c Hf qf K Lim Ch Nm Q0))).
   destruct (lin3x14_guard.rows_all_two restX _ 11 (Pnx (dP d2)) (FV,3) lo (hi+rowGrow d2 amK (x2 h2x) (S (S m))) Fr ltac:(clear - Lo;lia) ltac:(clear - Hi Lm;lia)) as (Ro & Rf).
   rewrite fronts_last in Rf. rewrite <-Rf. exact (lin3xb7_link.link_rows _ _ _ _ _ _ Ro).
Qed.
End Growth.
End Free.
