(* lin3xs6_z_xg2_free: lin3xg2_free WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xg2_free. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e267_class lin3e288_reserve lin3e318_three lin3e34_tr lin3e35_kap lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e579_class lin3e583_block lin3e584_row lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e93_sweep lin3ex6_open lin3ex6_tie lin3xs6_z_ex6_tie lin3ex6u_c_x12_guard lin3xs6_z_ex6u_c_x12_guard lin3ex6u_c_x14_guard lin3xs6_z_ex6u_c_x14_guard lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h48_s7 lin3h51_adm lin3h53_stack lin3h58_exit lin3h81_after lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i42_link lin3xs6_z_i42_link lin3i43_rows lin3xs6_z_i43_rows lin3i43_size lin3i49_form lin3xs6_z_i49_form lin3v20_mid lin3w03_size lin3xs6_z_w03_size lin3w09_cut lin3w10_size lin3xs6_z_w10_size lin3x12_guard lin3xs6_z_x12_guard lin3x14_guard lin3xs6_z_x14_guard lin3x20_guard.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values.
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route lin3h58_exit.
From L3 Require Import lin3ex6u_y01h_orbit lin3xg2_orbit.
From L3 Require lin3xg2_rows.
From L3 Require Import lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free.
From L3 Require Import lin3xg2_free.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation dscG := lin3i31_tower.dscG.
Local Opaque lin3h22_values.amountAt.
Local Notation ldat := lin3e41_tow.ldat.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation freeG := lin3xs6_z_x12_guard.freeG.
Local Notation free2G := lin3xs6_z_x14_guard.free2G.
Local Notation cutFront := lin3x12_guard.cutFront.
Local Opaque lin3e39_inst.lamT Z.pow.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition rowGuard (d:ldat) (r:Z) (u m:nat) v (f:lin3f27_link.front->lin3f27_link.front) : Prop := forall mg fr,(1<=mg<=mg)%Z ->
 freeG mg d r u m v (fr,3) (f fr,3) \/ free2G mg d r u m v (fr,3) (f fr,3).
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
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Rect : forall j,j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Variable ff : nat -> lin3f27_link.front -> lin3f27_link.front.
Hypothesis Guard2 : forall mg fr, (1<=mg<=mg)%Z -> freeG mg d2 amK (thirdDate h2x+q2) (S m) (cutFields d2 amK h2x q2) (fr,3) (cutFront q2,3).
Hypothesis Guard : forall j,j<=M -> rowGuard (ds j) (bT j) (dt Hf qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (ff j).
Local Notation twoR := (lin3xs6_z_ex6u_y01h_free.twoR n m h2x q2).
Local Notation allRows := (lin3xs6_z_ex6u_y01h_free.allRows n M m h2x q2 Hf qf).
Local Notation allFronts := (allFrontsG ff M q2).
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
Lemma word_in a : forall i j, i<=j<i+a -> List.In (cutj j) (wordj i a).
Proof.
 induction a as [|a IH];intros i j H;[exfalso;clear - H;lia|]. cbn [wordC]. destruct (Nat.eq_dec i j) as [->|N];[left;reflexivity|].
 right. apply IH. clear - H N. lia.
Qed.
Hypothesis Hcap : (Z.of_nat ka<=Z.of_nat ka)%Z.
Lemma rows_words a : forall i mg fr P, i+a=S M -> P=dP (ds i) -> (1<=mg)%Z -> (mg+Z.of_nat a<=mg+Z.of_nat a)%Z ->
 lin3xs6_z_w03_size.rowsAll2 mg P (fr,3) (wordj i a) (frontsG ff i a fr).
Proof.
 induction a as [|a IH];intros i mg fr P Ei EP M1 M2;[exact I|].
 assert (JM:i<=M) by (clear - Ei;lia). assert (Mg:(1<=mg<=mg)%Z) by (clear - M1 M2;lia).
 cbn [wordC frontsG]. cbv zeta. unfold cutRow at 1.
 apply lin3xs6_z_ex6u_c_x14_guard.all_cons;[exact (eq_sym EP)| |].
 - destruct (Guard i JM mg fr Mg) as [G|G];[|exact G]. apply lin3xs6_z_x14_guard.free_two;[|exact G].
   apply win_row;[exact JM|]. refine (grow_in _ _ _ _ (cutFields (ds i) (bT i) (Hf i) (qf i)) _ _). right. exact (word_in (S M) 0 i ltac:(clear - JM;lia)).
 - destruct a as [|a];[exact I|]. rewrite EP. apply IH;[clear - Ei;lia|exact (size n K i ltac:(clear - Ei EM K;lia))|clear - M1;lia|clear - M2;lia].
Qed.
Theorem rows_all f0 : lin3xs6_z_w03_size.rowsAll2 10 (Pnx up) (f0,3) allRows allFronts.
Proof.
 unfold allRows,allFrontsG,twoR. apply lin3xs6_z_ex6u_c_x14_guard.all_cons;[exact (eq_sym (below_two n))| |].
 - apply lin3xs6_z_x14_guard.free_two;[|exact (Guard2 10 f0 ltac:(clear;lia))]. apply window.
   + rewrite <-(below_two n). unfold Pnx. generalize up. clear. intros. lia.
   + rewrite <-(proj1 (chain_two n K) : dP (ds 0)=Pnx (dP d2)). pose proof (high_row M 0 eq_refl) as H. unfold Pnx in H. clear - H. lia.
   + apply (grow_in _ _ _ _ (cutFields d2 amK h2x q2)). left. reflexivity.
 - rewrite (below_two n). apply rows_words;[reflexivity|exact (eq_sym (proj1 (chain_two n K)))|clear;lia|clear - EM Hcap;lia].
Qed.
End Growth.
End Free.
