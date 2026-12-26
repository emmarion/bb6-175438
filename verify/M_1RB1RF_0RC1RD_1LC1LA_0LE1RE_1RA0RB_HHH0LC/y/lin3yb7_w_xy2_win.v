(* lin3yb7_w_xy2_win (stage lin3xy2), written by work/lin3xy2/gen_win.py from lin3yb7_w_xy2_rows: ONE ROW ALONE FITS ITS WINDOW, from the date bounds and the growth sum only (no row kind).
   win_row, win_two.  Used to read a ledger row (lin3yb7_w_xy2_rows.link_plain) before the kinds are known.  No level, no step bound. *)
From L3 Require lin3ya3_rows lin3yb1_rows2 lin3yb1_carry lin3yb1_again lin3xf3_ofree lin3xf3_root.
From L3 Require lin3e227_relay lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e257_budget lin3e288_reserve lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e584_row lin3e636_ports lin3e659_bound lin3e664_prefix lin3e695_drop lin3e714_train lin3e716_iter lin3e716_rear lin3e729_slots lin3ex6_open lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_rows lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i42_link lin3v20_mid lin3w03_size lin3w09_root lin3x03_calls lin3x03_root lin3x17_row lin3xg2_call lin3xg2_free lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xs6_z_xg2_free lin3xt3_lcut lin3ya7_rest lin3ya8_z_xt0_lkind lin3ya8_z_xt0_tall lin3w09_cut lin3h18_touch lin3h17_e512_turn lin3ex6u_c_i37_inst.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
From L3 Require lin3yb1_crows lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
From L3 Require lin3ya3_rows lin3yb1_rows2 lin3yb1_carry lin3yb1_again lin3xf3_ofree lin3xf3_root.
From L3 Require lin3e227_relay lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e257_budget lin3e288_reserve lin3e318_three lin3e39_inst lin3e41_fin lin3e41_tow lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e584_row lin3e636_ports lin3e659_bound lin3e664_prefix lin3e695_drop lin3e714_train lin3e716_iter lin3e716_rear lin3e729_slots lin3ex6_open lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_rows lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i38_root lin3i42_link lin3v20_mid lin3w03_size lin3w09_root lin3x03_calls lin3x03_root lin3x17_row lin3xg2_call lin3xg2_free lin3xg2_orbit lin3xg2_row lin3xg2_rows lin3xs6_z_xg2_free lin3xt3_lcut lin3ya7_rest lin3ya8_z_xt0_lkind lin3ya8_z_xt0_tall lin3w09_cut lin3h18_touch lin3h17_e512_turn lin3ex6u_c_i37_inst.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
From L3 Require lin3yb1_crows lin3ya8_z_xv4_link lin3xs6_z_xb7_link lin3i49_form lin3i03_meter lin3xy2_low lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit.
From L3 Require Import lin3b2_rle lin3xy2_tape lin3xy2_mid lin3xy2_step.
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
Local Notation carryEnd := lin3yb1_carry.carryEnd.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Theorem ends_genM n m (K:7<=level n) (HD:level n<=16*m+43) (Lim:forall Q, Q<=4*m+11 -> @rootLimit true (level n) Q) (Room:forall Q, Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) b d2 r2 l h h1 u fv o ws :
 Pnx (upperP (level n))=dP d2 -> (forall v,v<m -> callG n v=rowIn d2 r2 v) -> lin3xg2_row.rowGate d2 r2 h1 -> thirdDate h1<=m -> endBM b d2 r2 h1 u m fv o -> (b=true -> headKeepsM (Pnx (dP d2)) (childClock d2 r2 h1) h1 ws) ->
 rowsPassM (Pnx (dP d2)) (childClock d2 r2) l h h1 h1 ws ->
 lin3h18_touch.callAmount (level n) (2*m+4) (@lin3h17_e512_turn.refund true (level n) (2*m+4-2))=rowIn d2 r2 m -> level n<=16*h+43 ->
 lin3xy2_mid.endsCallM n m ((d2,r2)::l) h (mRuns (mBump (((d2,r2,u,m,fv),o)::liftM b ws))).
Proof.
 intros HP Eg (Rg & Pay) H1 E2 Hk Up EA HU FbN R t c S0. pose proof (lin3x03_calls.stack_from h _ _ _ _ _ _ (le_n h) S0) as S1.
 pose proof (lin3x03_calls.call_visitsU n (2*(2*m+4)+3) K (lin3x03_root.lim_call n m 0 (lin3xg2_call.lim0 n m Lim)) (lin3x03_root.room_call n m 0 (lin3xg2_call.room0 n m Room)) h HU FbN m ltac:(clear;lia)) as V.
 rewrite HP in V. pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1. pose proof (lin3w09_cut.over_visitsL _ d2 r2 m h1 Rg H1 Pay V1) as V2.
 cbn [lin3i36_visit.stackV] in S1. destruct (Up _ _ _ _ V2 S1) as (T0 & post0 & c0' & Run0 & O1 & W1).
 destruct (end_anyM b d2 r2 h1 u m fv o ws E2 Hk _ _ _ _ _ V1 O1 W1) as (T & post & c1 & Run1 & (_ & St) & Kp & (Hu & Vi & Ra & Li & Next)).
 symmetry in HP. pose proof (lin3i38_kept.keep_last d2 r2 (fromM u o) _ m Hu Next) as CK.
 destruct (lin3x03_root.last_callC n m 0 HD K (lin3xg2_call.lim0 n m Lim) (lin3xg2_call.room0 n m Room) d2 r2 FbN T post c1 _ _ HP Vi Ra Li CK EA St Kp) as (T1 & post1 & c2 & Run2 & Fr & Y & Kp2).
 rewrite (lin3i38_kept.rear_last d2 r2 (fromM u o) _ m _ Hu) in Kp2.

 pose proof (kept_runM d2 r2 u (S m) fv o T1 post1 _ ltac:(clear - Hu;lia) ltac:(replace (S m-1) with m by (clear;lia);exact Kp2)) as W2. rewrite HP in W2.
 exists c2. split;[exact (evstep_progress_trans _ _ _ _ Run0 (progress_trans _ _ _ _ Run1 Run2))|].
 exists T1,post1. split;[exact Fr|]. split;[exact Y|].
 cbn [lin3f27_fold.rowsRuns mBump mRuns itemRuns lin3i38_kept.topP]. rewrite HP. exact W2.
Qed.
Section Win.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat) (u2:nat) (uu:nat->nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis K2 : dt2 h2x q2<=u2<m.
Hypothesis Kd : forall j,j<=M -> dt Hf qf j<=uu j<=Mj j.
Local Notation Mz j := (Z.of_nat (Mj j)+1)%Z.
Lemma grow_later d r u v mm : u<=v<=mm -> (Z.of_nat (rowGrow d r v mm)<=growB (Z.of_nat u) (Z.of_nat mm) (Z.of_nat (dP d)))%Z.
Proof.
 intros (A & B). refine (Z.le_trans _ _ _ (lin3xs6_z_xg2_free.grow_one d r v mm B) _). unfold growB.
 pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat mm-Z.of_nat v) (Z.of_nat mm-Z.of_nat u) (Z.of_nat (dP d)+3) ltac:(clear;lia) ltac:(clear - A;lia)) as X. clear - X A. lia.
Qed.
Lemma grow_dead d r u v mm m1 : u<=v<=mm -> mm<=m1 -> (Z.of_nat (rowGrow d r v mm)<=growB (Z.of_nat u) (Z.of_nat m1) (Z.of_nat (dP d)))%Z.
Proof.
 intros A B. refine (Z.le_trans _ _ _ (grow_later d r u v mm A) _). unfold growB.
 pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat mm-Z.of_nat u) (Z.of_nat m1-Z.of_nat u) (Z.of_nat (dP d)+3) ltac:(clear;lia) ltac:(clear - B;lia)) as X. clear - X B. lia.
Qed.
Lemma grow_one i mm : i<=M -> uu i<=mm<=S (Mj i) -> (Z.of_nat (rowGrow (ds i) (bT i) (uu i) mm)<=growB (Z.of_nat (dt Hf qf i)) (Mz i) (sizeZ (Z.of_nat (P0K ka)) (S i)))%Z.
Proof.
 intros I H. rewrite <-(lin3xs6_z_xg2_free.size_row n M K EM i ltac:(clear - I EM K;lia)). replace (Mz i) with (Z.of_nat (S (Mj i))) by (clear;lia).
 exact (grow_dead _ _ _ _ _ _ (conj (proj1 (Kd i I)) (proj1 H)) (proj2 H)).
Qed.
Lemma growB_pos u v P : (0<=u<=v -> 0<=P -> 0<=growB u v P)%Z.
Proof. intros H P0. unfold growB. pose proof (Z.mul_nonneg_nonneg (v-u) (P+3) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma sizeZ_pos X i : (0<=X -> 0<=sizeZ X i)%Z.
Proof. intro H. induction i as [|i IH];cbn [sizeZ];lia. Qed.
Lemma grow_in a : forall i j, i<=j<i+a -> i+a<=S M ->
 (growB (Z.of_nat (dt Hf qf j)) (Mz j) (sizeZ (Z.of_nat (P0K ka)) (S j))<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) i a)%Z.
Proof.
 assert (Ps:forall j,j<=M -> (0<=growB (Z.of_nat (dt Hf qf j)) (Mz j) (sizeZ (Z.of_nat (P0K ka)) (S j)))%Z).
 { intros j J. apply growB_pos;[|apply sizeZ_pos;lia]. pose proof (Kd j J) as D. clear - D. lia. }
 assert (Pt:forall a i,i+a<=S M -> (0<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) i a)%Z).
 { intro b. induction b as [|b IH];intros i I;[apply Z.le_refl|cbn [growS]]. pose proof (Ps i ltac:(clear - I;lia)). specialize (IH (S i) ltac:(clear - I;lia)). lia. }
 induction a as [|a IH];intros i j H I;[exfalso;clear - H;lia|]. cbn [growS]. destruct (Nat.eq_dec i j) as [->|N].
 - specialize (Pt a (S j) ltac:(clear - I;lia)). lia.
 - specialize (IH (S i) j ltac:(clear - H N;lia) ltac:(clear - I;lia)). pose proof (Ps i ltac:(clear - I;lia)). lia.
Qed.
Lemma grow_two m1 : u2<=m1<=S (S m) -> (Z.of_nat (rowGrow d2 amK u2 m1)<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0))%Z.
Proof.
 intros (H1 & H2). destruct K2 as (D1 & D2). pose proof (grow_dead d2 amK (dt2 h2x q2) u2 m1 (S (S m)) (conj D1 H1) H2) as B. rewrite (lin3xs6_z_xg2_free.size_two n M K EM) in B.
 replace (Z.of_nat m+2)%Z with (Z.of_nat (S (S m))) by (clear;lia). exact B.
Qed.
Local Notation T := (dP (lin3e584_row.profile (level n) M)).
Variables CR QE : nat.
Local Notation rootG := (rowGrow (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE)).
Hypothesis Late : CR<S QE.
Hypothesis Gz : lin3xf3_ofree.growthO (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j).
Lemma window d g : up<=dP d -> Pnx (dP d)<=T -> g+rootG<=8*T -> Pnx (dP d)+39+g+4<=lin3e714_train.limit (dP d).
Proof.
 intros A B Gr. assert (EZ:exists z,M=S z) by (exists (M-1);clear - EM K;lia). destruct EZ as (z & EZ).
 pose proof (lin3w03_size.limit_up ka z ltac:(clear - EM EZ;lia)) as L. rewrite <-EZ in L. pose proof (lin3i49_form.limit_mono up (dP d) A) as Lm.
 pose proof (lin3xs6_z_xg2_free.up_z n) as U.
 revert L Lm Gr B U A. generalize (lin3e714_train.limit up) (lin3e714_train.limit (dP d)) rootG T up (P0K ka).
 unfold Pnx. generalize (dP d). clear. intros. lia.
Qed.
Lemma sum_one g s2 : (Z.of_nat g<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0))%Z \/ s2<=M /\ (Z.of_nat g<=growB (Z.of_nat (dt Hf qf s2)) (Mz s2) (sizeZ (Z.of_nat (P0K ka)) (S s2)))%Z -> g+rootG<=8*T.
Proof.
 intro H. apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,(lin3xs6_z_xg2_free.top_row n M),(lin3xs6_z_xg2_free.size_row n M K EM (S M) ltac:(clear - EM K;lia)).
 pose proof (Z.le_trans _ _ _ (Nat2Z.is_nonneg _) (grow_two (S m) ltac:(pose proof K2 as D;clear - D;lia))) as B.
 assert (A0:(0<=growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M))%Z).
 { refine (Z.le_trans _ _ _ _ (grow_in (S M) 0 0 ltac:(clear;lia) (le_n _))). apply growB_pos;[|apply sizeZ_pos;lia]. pose proof (Kd 0 ltac:(clear;lia)) as D. clear - D. lia. }
 assert (H':(Z.of_nat g<=growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)+growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M))%Z).
 { destruct H as [H|(H1 & H)];[lia|]. pose proof (grow_in (S M) 0 s2 ltac:(clear - H1;lia) (le_n _)). lia. }
 pose proof (lin3xs6_z_xg2_free.grow_one (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) CR (S QE) (Nat.lt_le_incl _ _ Late)) as C.
 change (dP (lin3e257_measured.lowD (level n) 3)) with up in C. rewrite lin3xs6_z_xg2_free.up_z in C.
 pose proof Gz as G. unfold lin3xf3_ofree.growthO in G. rewrite Nat2Z.inj_succ,<-Z.add_1_r in C.
 change (Z.of_nat 8) with 8%Z. revert H' C G. generalize rootG. intro g'.
 generalize (growS (Z.of_nat (P0K ka)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Mz j) 0 (S M)). intro s.
 generalize (growB (Z.of_nat (dt2 h2x q2)) (Z.of_nat m+2) (sizeZ (Z.of_nat (P0K ka)) 0)). intro b'.
 generalize (growB (Z.of_nat CR) (Z.of_nat QE+1) (8*Z.of_nat (P0K ka)+16)) (sizeZ (Z.of_nat (P0K ka)) (S (S M))). clear. intros. lia.
Qed.
Lemma win_row j mm : j<=M -> uu j<=mm<=S (Mj j) -> Pnx (dP (ds j))+39+rowGrow (ds j) (bT j) (uu j) mm+4<=lin3e714_train.limit (dP (ds j)).
Proof.
 intros J H. apply window;[exact (lin3xs6_z_xg2_free.low_row n K j ltac:(clear - J EM K;lia))|exact (lin3xs6_z_xg2_free.high_row n M K EM (M-j) j ltac:(clear - J;lia))|].
 apply (sum_one _ j). right. split;[exact J|exact (grow_one j mm J H)].
Qed.
Lemma win_two mm : u2<=mm<=S (S m) -> Pnx (dP d2)+39+rowGrow d2 amK u2 mm+4<=lin3e714_train.limit (dP d2).
Proof.
 intro H. apply window.
 - rewrite <-(lin3xg2_orbit.below_two n). unfold Pnx. generalize up. clear. intros. lia.
 - rewrite <-(proj1 (lin3xg2_orbit.chain_two n K) : dP (ds 0)=Pnx (dP d2)). pose proof (lin3xs6_z_xg2_free.high_row n M K EM M 0 eq_refl) as X. unfold Pnx in X. clear - X. lia.
 - apply (sum_one _ 0). left. exact (grow_two mm H).
Qed.
End Win.
