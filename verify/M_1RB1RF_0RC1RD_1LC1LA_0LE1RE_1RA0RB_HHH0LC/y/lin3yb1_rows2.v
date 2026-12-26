(* lin3yb1_rows2 (stage lin3yb1, by hand): THE LINE'S ROWS WITH A KIND PER ROW, ROW TWO VISITED ONCE MORE (lin3ya3_rows for the low root of remainder 3).
   againLink : the link of row two with deadline S (S m), from any front but FV (its rows start at FE).
   rowsBumpedG : lin3ya7_third.rowsBumped over the general orbit midOrbitG.
   rows_bumped : one kind per row (lin3ya3_rows), row two goes on (lin3yb1_again.keepRow) and has againLink, both growth sums -> rowsBumpedG.  No level, no step bound. *)
From L3 Require lin3ya3_rows lin3yb1_again lin3xf3_ofree lin3xf3_root lin3ya7_third lin3yb1_step2.
From L3 Require lin3e227_relay lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e257_budget lin3e288_reserve lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e584_row lin3e636_ports lin3e659_bound lin3e664_prefix lin3e695_drop lin3e714_train lin3e716_iter lin3e716_rear lin3e729_slots lin3ex6_open lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_rows lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i42_link lin3v20_mid lin3w03_size lin3w09_root lin3x03_calls lin3x03_root lin3x17_row lin3xg2_call lin3xg2_free lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xs6_z_xg2_free lin3xt3_lcut lin3ya7_rest lin3ya8_z_xt0_lkind lin3ya8_z_xt0_tall lin3w09_cut lin3h18_touch lin3h17_e512_turn lin3ex6u_c_i37_inst.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callG := lin3i36_line.callG.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation bump := lin3i38_root.bump.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Definition rowsBumpedG (N m CR QE:nat) : Prop := exists lc lt qs hc P g ws all,
 lin3xg2_call.midOrbitG N m 80 lc lt qs hc P g ws /\
 lin3xf3_root.visitedOnce (Pnx (upperP (level N))) (rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S m)) (bump ws) /\
 (forall wz,lin3v20_mid.midRows lt qs (bump ws) wz -> wz=all) /\ length all=N /\
 rowsGrow all+rowGrow (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) CR (S QE)<=8*dP (lin3e584_row.profile (level N) (N-2)) /\
 (forall lo hi,Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upperP (level N)))+39)<=lo -> hi+rowsGrow all+4<=lin3e714_train.limit (Pnx (upperP (level N))) ->
  lin3xs6_z_xb7_link.linkOK 10 (Pnx (upperP (level N))) (FE,3) (F1,3) lo hi all).
Definition againLink (d:ldat) (r:Z) (u m:nat) v (f:lin3f27_link.front->lin3f27_link.front) : Prop := forall mg fr,(1<=mg)%Z -> fr<>FV -> rowGrow d r u (S m)+4<=lin3e714_train.limit (dP d) ->
 lin3xs6_z_x12_guard.freeG mg d r u (S (S m)) v (fr,3) (f fr,3) \/ lin3xs6_z_x14_guard.free2G mg d r u (S (S m)) v (fr,3) (f fr,3) \/ lin3ya8_z_xt0_tall.linkAt mg (d,r,u,S (S m),v) (fr,3) (f fr,3).
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat) (u2:nat) (v2:lin3e257_budget.fields) (uu:nat->nat) (vv:nat->lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Local Notation twoKind := (lin3ya3_rows.twoKind n m h2x q2 u2 v2).
Local Notation rowKind := (lin3ya3_rows.rowKind n h2x c Hf qf uu vv).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Rect : forall j,j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Hypothesis Two : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x).
Variables (f2:lin3f27_link.front->lin3f27_link.front) (ff:nat->lin3f27_link.front->lin3f27_link.front).
Hypothesis K2 : twoKind f2.
Hypothesis Kd : forall j,j<=M -> rowKind j (ff j).
Hypothesis Go : lin3yb1_again.keepRow d2 amK u2 m.
Hypothesis Ag : againLink d2 amK u2 m v2 f2.
Local Notation allAt := (lin3ya3_rows.allAt n M m h2x Hf u2 v2 uu vv).
Local Notation listed := (lin3ya3_rows.listed n m h2x c Hf u2 v2 uu vv).
Local Notation wordAt := (lin3ya3_rows.wordAt n h2x Hf uu vv).
Lemma cM : c<M. Proof. exact (proj2 (proj2 Ch)). Qed.
Theorem visited_two : lin3xf3_root.visitedOnce (Pnx up) (rowIn (lin3e41_fin.d3K ka 0 0 0) amK (S m)) (bump listed).
Proof.
 intro X. destruct Go as (A & B). pose proof (lin3yb1_again.visited_keep d2 amK u2 (S m) v2 (wordAt 0 (S c)) X (conj (Nat.lt_lt_succ_r _ _ A) B)) as H.
 rewrite <-(lin3xg2_orbit.below_two n) in H.
 assert (E1:forall v,rowIn (lin3e41_fin.d3K ka 0 0 0) amK v=rowIn d2 amK v) by (intro v;unfold lin3e570_row.rowIn;cbn [lin3e41_fin.d3K dlam dkap];reflexivity).
 rewrite E1. exact H.
Qed.
Theorem shape_two wz : lin3v20_mid.midRows (lin3xg2_orbit.ltAll n M c) (lin3xg2_orbit.qsAll M c qf) (bump listed) wz -> wz=bump allAt.
Proof.
 pose proof cM as CM. intros (E & _). rewrite E. unfold lin3xg2_orbit.ltAll,lin3xg2_orbit.qsAll,lin3ya3_rows.listed,lin3ya3_rows.allAt.
 replace (M-c) with (S (M-S c)) by (clear - CM;lia). rewrite (lin3ya3_rows.ties_at n M h2x c Hf qf uu vv Ti ff Kd (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)).
 replace (S M) with (S c+S (M-S c)) by (clear - CM;lia). rewrite lin3ya3_rows.app_at. reflexivity.
Qed.
Local Notation T := (dP (lin3e584_row.profile (level n) M)).
Variables CR QE : nat.
Local Notation rootG := (rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE)).
Hypothesis Late : CR<S QE.
Hypothesis Gz : growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Hypothesis Go2 : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
Theorem grow_two : rowsGrow (bump allAt)+rootG<=8*T.
Proof.
 apply Nat2Z.inj_le. unfold lin3ya3_rows.allAt. cbn [lin3i38_root.bump]. rewrite lin3xs6_z_xg2_free.grow_cons,!Nat2Z.inj_add,Nat2Z.inj_mul,(lin3xs6_z_xg2_free.top_row n M),(lin3xs6_z_xg2_free.size_row n M K EM (S M) ltac:(clear - EM K;lia)).
 pose proof (lin3ya3_rows.grow_words n M h2x c Hf qf uu vv K EM ff Kd (S M) 0 (le_n _)) as A. destruct K2 as (_ & _ & D1 & D2).
 pose proof (lin3ya3_rows.grow_later d2 amK (dt2 h2x q2) u2 (S (S m)) (conj D1 (Nat.lt_le_incl _ _ (Nat.lt_lt_succ_r _ _ (Nat.lt_lt_succ_r _ _ D2))))) as B. rewrite (lin3xs6_z_xg2_free.size_two n M K EM) in B.
 pose proof (lin3xs6_z_xg2_free.grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with up in C. rewrite lin3xs6_z_xg2_free.up_z in C.
 pose proof Go2 as G. unfold lin3xf3_ofree.growthO in G. replace (Z.of_nat (S (S m))) with (Z.of_nat m+2)%Z in B by (clear;lia). rewrite Nat2Z.inj_succ,<-Z.add_1_r in C.
 change (Z.of_nat 8) with 8%Z. revert A B C G.
 generalize (rowsGrow (wordAt 0 (S M))) (rowGrow d2 amK u2 (S (S m))) rootG. intros a b g.
 generalize (growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat QE+1) (8*Z.of_nat (P0K ka)+16)) (sizeZ (Z.of_nat (P0K ka)) (S (S M))). clear. intros. lia.
Qed.
Lemma window2 g : g<=rowsGrow (bump allAt) -> Pnx (dP d2)+39+g+4<=lin3e714_train.limit (dP d2).
Proof.
 intro G. assert (A:up<=dP d2) by (rewrite <-(lin3xg2_orbit.below_two n);unfold Pnx;generalize up;clear;intros;lia).
 assert (B:Pnx (dP d2)<=T) by (rewrite <-(proj1 (lin3xg2_orbit.chain_two n K) : dP (ds 0)=Pnx (dP d2));pose proof (lin3xs6_z_xg2_free.high_row n M K EM M 0 eq_refl) as H;unfold Pnx in H;clear - H;lia).
 assert (EZ:exists z,M=S z) by (exists (M-1);clear - EM K;lia). destruct EZ as (z & EZ).
 pose proof (lin3w03_size.limit_up ka z ltac:(clear - EM EZ;lia)) as L. rewrite <-EZ in L. pose proof (lin3i49_form.limit_mono up (dP d2) A) as Lm. pose proof grow_two as Gr.
 pose proof (lin3xs6_z_xg2_free.up_z n) as U.
 revert L Lm Gr B G U A. generalize (lin3e714_train.limit up) (lin3e714_train.limit (dP d2)) (rowsGrow (bump allAt)) rootG T up (P0K ka).
 unfold Pnx. generalize (dP d2). clear. intros. lia.
Qed.
Lemma window1 : rowGrow d2 amK u2 (S m)+4<=lin3e714_train.limit (dP d2).
Proof.
 pose proof (lin3ya3_rows.window n M m h2x q2 c Hf qf u2 v2 uu vv K EM f2 ff K2 Kd CR QE Late Gz d2 (rowGrow d2 amK u2 (S m))) as W.
 assert (Pnx (dP d2)+39+rowGrow d2 amK u2 (S m)+4<=lin3e714_train.limit (dP d2)) as X;[apply W|clear - X;lia].
 - rewrite <-(lin3xg2_orbit.below_two n). unfold Pnx. generalize up. clear. intros. lia.
 - rewrite <-(proj1 (lin3xg2_orbit.chain_two n K) : dP (ds 0)=Pnx (dP d2)). pose proof (lin3xs6_z_xg2_free.high_row n M K EM M 0 eq_refl) as H. unfold Pnx in H. clear - H. lia.
 - apply (lin3xs6_z_xg2_free.grow_in _ _ _ _ v2). left. reflexivity.
Qed.
Theorem links_two f0 : f0<>FV -> lin3ya8_z_xt0_tall.linksAt 10 (Pnx up) (f0,3) (bump allAt) (lin3ya3_rows.frontsAt M f2 ff f0).
Proof.
 intro Nf. unfold lin3ya3_rows.allAt,lin3ya3_rows.frontsAt. cbn [lin3i38_root.bump lin3ya8_z_xt0_tall.linksAt]. split;[exact (eq_sym (lin3xg2_orbit.below_two n))|]. split.
 - apply lin3ya8_z_xt0_lkind.link_of;[|exact (Ag 10%Z f0 ltac:(clear;lia) Nf window1)]. apply window2.
   apply (lin3xs6_z_xg2_free.grow_in _ _ _ _ v2). left. reflexivity.
 - rewrite (lin3xg2_orbit.below_two n). exact (lin3ya3_rows.links_words n M m h2x q2 c Hf qf u2 v2 uu vv K EM f2 ff K2 Kd CR QE Late Gz (S M) 0 (10+1)%Z _ _ eq_refl (eq_sym (proj1 (lin3xg2_orbit.chain_two n K))) ltac:(clear;lia)).
Qed.
(* MAIN *)
Theorem rows_bumped : (forall f0,lin3xg2_free.lastG ff 0 (S M) (f2 f0)=F1) -> rowsBumpedG n m CR QE.
Proof.
 intro Fr. do 7 eexists. exists (bump allAt). split;[exact (lin3ya3_rows.orbit_at n M m h2x q2 c Hf qf u2 v2 uu vv K EM Lf Lim Room Ch Sz Ti Rect Two f2 ff K2 Kd)|].
 split;[exact visited_two|]. split;[exact shape_two|].
 split;[unfold lin3ya3_rows.allAt;cbn [lin3i38_root.bump length];rewrite lin3ya3_rows.len_at;clear - EM;unfold level in EM;lia|].
 split;[replace (n-2) with M by (clear - EM;unfold level in EM;lia);exact grow_two|].
 intros lo hi Lo Hi. pose proof (lin3ya8_z_xt0_tall.links_ok (bump allAt) (lin3ya3_rows.frontsAt M f2 ff FE) 10 _ (FE,3) lo hi (links_two FE ltac:(discriminate)) Lo Hi) as H.
 rewrite (lin3ya3_rows.last_at M f2 ff FE),(Fr FE) in H. exact H.
Qed.
End Rows.
