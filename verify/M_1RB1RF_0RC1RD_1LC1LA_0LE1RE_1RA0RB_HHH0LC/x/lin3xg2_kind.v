(* lin3xg2_kind: the row kinds (cut, tied) as rowPass + rowGuard from their numbers, and rows_sound: one kind per row gives rowsFact *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e267_class lin3e288_reserve lin3e318_three lin3e34_tr lin3e35_kap lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e579_class lin3e583_block lin3e584_row lin3e695_drop lin3e714_train lin3e93_sweep lin3ex6_open lin3ex6_tie lin3ex6u_c_x12_guard lin3ex6u_c_x14_guard lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h48_s7 lin3h51_adm lin3h53_stack lin3h58_exit lin3h81_after lin3i27_grow lin3i31_tower lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3i42_link lin3i43_rows lin3i43_size lin3i49_form lin3v20_mid lin3w03_size lin3w09_cut lin3w10_size lin3x12_guard lin3x14_guard lin3x20_guard.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route lin3h58_exit.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation profile := lin3e584_row.profile.
Local Opaque lin3h22_values.amountAt.
Local Notation cutFields := lin3i38_kept.cutFields.
From L3 Require Import lin3ex6u_y01h_orbit lin3xg2_orbit.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation freeG := lin3x12_guard.freeG.
Local Notation cutFront := lin3x12_guard.cutFront.
Local Notation tieFront3 := lin3x20_guard.tieFront3.
Local Opaque lin3e39_inst.lamT Z.pow.
Local Open Scope Z_scope.
From L3 Require lin3xe5_rows lin3xe5_guard lin3xg2_rows.
From L3 Require Import lin3ex6u_y01h_free.
Local Open Scope nat_scope.
From L3 Require lin3i43_rows lin3xe5_guard lin3xe5_rows lin3xg2_row lin3xg2_call lin3x21_safe lin3x12_line lin3h05_origin lin3w03_size lin3v20_mid.
From L3 Require Import lin3xg2_free.
(* INTERFACE, rows as a whole: everything the level step reads of the table of rows (CR = the root's date, QE = the last turn) *)
Definition rowsFact (N m CR QE:nat) : Prop := exists lc lt qs hc P g ws all fs,
 lin3xg2_call.midOrbitG N m 80 lc lt qs hc P g ws /\ (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) /\ length all=N /\
 rowsGrow all+rowGrow (lin3e257_measured.lowD (level N) 3) (@lin3h15_e504_hist.due true (level N) 0) CR (S QE)<=8*dP (profile (level N) (N-2)) /\
 (forall f0,lin3w03_size.rowsAll2 10 (Pnx (upperP (level N))) (f0,3) all fs) /\ (forall f0,List.last fs f0=(lin3f27_link.F1,3)).
Section Kinds.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Tight2 : lin3x21_safe.tightL ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.K2 h2x).
Hypothesis Three : lin3xg2_rows.rowThree n Hf qf.
Hypothesis Corn : forall j,j<M -> lin3x12_line.cornL ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf (S j)) (lin3ex6u_y01h_rows.Kf Hf (S j)).
Lemma rect_at j : j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Proof. eapply lin3xg2_rows.rects;eassumption. Qed.
Lemma base_at j : childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j) 0=bT j.
Proof. exact (eq_sym (lin3i27_grow.baseT_low n d2 ds j)). Qed.
Let K7 : 7<=ka := proj1 (k7 n K).
(* INTERFACE, one row of the table: the pass (asked only at the listed rows j<=c) and the guard with the front f it leaves *)
Definition kindAt (j:nat) (f:lin3f27_link.front->lin3f27_link.front) : Prop :=
 (j<=c -> lin3xg2_row.rowPass (ds j) (bT j) (Hf j) (dt Hf qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j))) /\
 rowGuard (ds j) (bT j) (dt Hf qf j) (Mj j) (cutFields (ds j) (bT j) (Hf j) (qf j)) f.
(* KIND 1: cut (date under the deadline, toll paid at u/2 and at some later marker, zero marker at the last visit) *)
Theorem kind_cut j : j<=c -> dt Hf qf j<Mj j -> lin3xe5_rows.cutNum1 ka (S j) (dt Hf qf j) (Mj j-1) -> kindAt j (fun _=>cutFront (qf j)).
Proof.
 intros J Lt N. assert (JM:j<=M) by (pose proof (proj2 (proj2 Ch)) as CM;clear - J CM;lia).
 assert (Big:8*ka+400<=Hf j) by exact (proj2 (proj2 (proj2 Sz)) j J).
 destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (facts_row n M K EM j JM) as (_ & Ra & Li & Co & Dh).
 pose proof (rect_at j JM) as R. pose proof (base_at j) as E0.
 assert (Tl:(tollL (dP (ds j))<=rowPrice (ds j) (bT j) (dt Hf qf j))%Z) by (eapply lin3xg2_rows.toll_cut;eassumption).
 assert (Age:_) by exact (age_all ka (ds j) (S (S j)) (Hf j) (qf j) Dh Big). split.
 - intros _. apply (lin3xg2_row.pass_cut (ds j) (bT j) (S (S j))).
   exact (lin3xg2_row.fit_rect (ds j) (bT j) _ _ (Hf j) (qf j) R E0 (S (S j)) (Mj j) (proj1 (proj2 Sz) j) El Ra Li Co Age Tl Lt).
 - intros mg fr Mg. left.
   assert (Un:(lin3e573_order.valueAt (ds j) (bT j) (Mj j-1) 0<=lin3e9_unit.AP (dP (ds j)))%Z) by (eapply lin3xg2_rows.under_cut;eassumption).
   assert (B:lin3e27_geo.vL (lamT (S (S j))) (kapT ka (S (S j))) (bT j)=lin3ex6u_y01h_rows.rowW ka j) by (eapply lin3xg2_rows.row_base;eassumption).
   destruct (lin3xg2_rows.first_cut n h2x Hf qf K j N) as (jT & J1 & Fi).
   rewrite <-E0 in B,Tl,Un |- *.
   refine (lin3xe5_guard.cut_free1 ka (S (S j)) (ds j) _ _ (Hf j) (qf j) K7 El Ek Ep R (Mj j) jT _ mg fr ltac:(clear - JM EM;lia) (proj1 (proj2 Sz) j)
    Ra Li Co Age Tl Lt Un J1 B Fi _ Mg).
   unfold thirdDate. clear - Big K JM EM. lia.
Qed.
(* KIND 2: tied (date = deadline); no number beyond the rectangle *)
Theorem kind_tie j : j<=M -> dt Hf qf j=Mj j -> kindAt j (tieFront3 (qf j)).
Proof.
 intros JM Eq. pose proof (rect_at j JM) as R. destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). unfold kindAt. rewrite <-Eq. rewrite <-(base_at j). split.
 - intros _. exact (lin3xg2_row.pass_tie _ _ (Hf j) (qf j) (proj1 (proj2 Sz) j) (lin3xg2_row.fund_rect _ _ _ _ _ _ R eq_refl (proj1 (proj2 Sz) j))).
 - intros mg fr Mg. right. exact (lin3ex6_tie.tie_free3 ka (S (S j)) (ds j) _ _ (Hf j) (qf j) K7 El Ek Ep R (proj1 (proj2 Sz) j) mg fr Mg).
Qed.
(* a row above the listed ones is tied *)
Theorem kind_above j : c<j<=M -> kindAt j (tieFront3 (qf j)).
Proof.
 intro J. apply kind_tie;[exact (proj2 J)|]. destruct j as [|i];[exfalso;clear - J;lia|]. symmetry. exact (proj1 Ti i ltac:(clear - J;lia)).
Qed.
Hypothesis Num2 : lin3xe5_rows.cutNum1 ka 0 (dt2 h2x q2) m.
Let Two := lin3xg2_rows.rect_twod n M m h2x q2 c Hf qf K Lim Ch Tight2.
Let Toll2 := lin3xg2_rows.toll_two n m h2x q2 K Lim Num2.
Lemma guard_two mg fr : (1<=mg<=1073000000)%Z -> freeG mg d2 amK (thirdDate h2x+q2) (S m) (cutFields d2 amK h2x q2) (fr,3) (cutFront q2,3).
Proof.
 intro Mg. assert (Big:8*ka+400<=h2x) by exact (proj1 (proj2 (proj2 Sz))). pose proof (proj1 Ch) as Lt. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 pose proof (lin3xg2_rows.base_two n m K Lim) as B. rewrite lam3_T,(kap3K_T ka) in B.
 destruct (lin3xg2_rows.first_two1 n m h2x q2 K Num2) as (jT & J1 & Fi).
 refine (lin3xe5_guard.cut_free1 ka 1 d2 _ _ h2x q2 K7 El Ek Ep Two (S m) jT _ mg fr ltac:(clear - K;lia) (proj1 Sz)
  (two_rapid n K) (lin3i37_inst.lined_d3 ka 80 80 0 K7) (compatible_two n K)
  (age_all ka d2 1 _ _ (two_size n K) Big) Toll2 (Nat.lt_lt_succ_r _ _ Lt) _ J1 B Fi _ Mg).
 - replace (S m-1) with m by (clear;lia). eapply lin3xg2_rows.under_two;eassumption.
 - unfold thirdDate. clear - Big K. lia.
Qed.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Hcap : (Z.of_nat ka<=1072000000)%Z.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Gz : growthZ (Z.of_nat (P0K ka)) M (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (dt2 h2x q2)) (fun j=>Z.of_nat (dt Hf qf j)) (fun j=>Z.of_nat (Mj j)).
(* MAIN: one kindAt per row and the last front give all the level step reads *)
Theorem rows_sound (ff:nat->lin3f27_link.front->lin3f27_link.front) :
 (forall j,j<=M -> kindAt j (ff j)) -> lastG ff 0 (S M) (cutFront q2)=lin3f27_link.F1 -> rowsFact n m CR QE.
Proof.
 intros Kd Fr. do 7 eexists. exists (lin3ex6u_y01h_free.allRows n M m h2x q2 Hf qf),(allFrontsG ff M q2). split;[|split;[|split;[|split;[|split]]]].
 - eapply orbit_all;try eassumption;[exact rect_at|]. exact (fun j J=>proj1 (Kd j (Nat.le_trans _ _ _ J (Nat.lt_le_incl _ _ (proj2 (proj2 Ch))))) J).
 - eapply shape_all;eassumption.
 - rewrite count_all. clear - EM. unfold level in EM. lia.
 - replace (n-2) with M by (clear - EM;unfold level in EM;lia). eapply grow_all;eassumption.
 - intro f0. eapply rows_all;try eassumption;[exact guard_two|exact (fun j J=>proj2 (Kd j J))].
 - intro f0. rewrite last_all,Fr. reflexivity.
Qed.
End Kinds.
