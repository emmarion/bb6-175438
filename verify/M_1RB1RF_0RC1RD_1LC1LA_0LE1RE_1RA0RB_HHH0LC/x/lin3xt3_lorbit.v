(* lin3xt3_lorbit (written by work/lin3xt3/gen_line.py): lin3xf4_orbit where every row above the tie may be unpaid at its first date: orbit_all gives lin3xt3_lroot.midOrbitV; one_due is the step for ONE unpaid row of any index *)
From L3 Require lin3xt3_lcut lin3xt3_lroot lin3xt3_ltwo lin3xt3_lrows lin3w36_row lin3xf4_two lin3e774_third lin3f59_rows lin3e786_good.

From L3 Require lin3xf4_cap lin3xt3_lrows lin3xf4_cut lin3xf4_two lin3xf4_root lin3e786_good lin3e774_residue lin3e774_land lin3e772_index lin3e40_w4 lin3i40_toll lin3i43_rows lin3i43_cut lin3h32_rows lin3i37_row lin3h68_price.

From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e267_class lin3e270_range lin3e27_geo lin3e288_reserve lin3e318_three lin3e34_tr lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e583_block lin3e584_row lin3e648_wide lin3e658_general lin3e695_drop lin3e695_line lin3e93_sweep lin3e9_inv lin3ex6_mid lin3ex6_open lin3ex6u_c_h50_bridge lin3ex6u_c_i37_inst lin3ex6u_c_w09_rect lin3ex6u_c_x03_v_i35_ten lin3ex6u_y01h_rows lin3f27_fold lin3h05_origin lin3h17_e546_gate lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h48_s7 lin3h51_adm lin3h53_stack lin3h78_wide lin3h81_after lin3h85_turn lin3h87_two lin3i27_grow lin3i31_tower lin3i34_ten lin3i35_chain lin3i36_line lin3i36_visit lin3i37_bridge lin3i37_inst lin3i38_kept lin3w09_cut lin3w09_root lin3x17_row lin3x24_calls.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route.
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
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
From L3 Require lin3xe5_rows.
From L3 Require Import lin3ex6u_y01h_orbit.
(* the row j+3 with its state e j *)
Definition cutRowE (n h2x:nat) (Hf qf:nat->nat) (e:nat->bool) (j:nat) : lin3f27_fold.rowD :=
 (dscG (level n) j,lin3i27_grow.baseT n (lin3e41_fin.d3K (level n) 80 80 0) (dscG (level n)) j,lin3xt3_lcut.dateOf (e j) (thirdDate (Hf j)+qf j),Mf h2x Hf j,
  lin3xt3_lcut.wordOf (e j) (dscG (level n) j) (lin3i27_grow.baseT n (lin3e41_fin.d3K (level n) 80 80 0) (dscG (level n)) j) (Hf j) (qf j)).
Fixpoint wordE (n h2x:nat) (Hf qf:nat->nat) (e:nat->bool) (i a:nat) : list lin3f27_fold.rowD := match a with O => [] | S a' => cutRowE n h2x Hf qf e i::wordE n h2x Hf qf e (S i) a' end.
(* the class of the price in the short window, from the residue of the marker: rows two and three *)
Lemma no_middle P y : (15*lin3e772_index.chargeAt P y<=112*4^Z.of_nat P)%Z -> lin3e774_residue.middle P y -> False.
Proof. intros A [B _]. unfold lin3e774_residue.scale in B. lia. Qed.
Section Orbit.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat) (e2:bool) (e:nat->bool).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Local Notation cutRow := (cutRowE n h2x Hf qf e).
Local Notation wordC := (wordE n h2x Hf qf e).
Local Notation x2 := (thirdDate h2x+q2).
Definition wsAll : list lin3f27_fold.rowD := (d2,amK,lin3xt3_lcut.dateOf e2 x2,m,lin3xt3_lcut.wordOf e2 d2 amK h2x q2)::wordC 0 (S c).
Hypothesis K : 9<=ka<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : liftsAt ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Ch : lin3ex6u_y01h_rows.rowChain M m h2x q2 c Hf qf.
Hypothesis Nm : lin3xt3_lrows.rowNumsV ka M m h2x q2 c Hf qf e2 e.
Hypothesis Sz : rowSizes ka h2x q2 c Hf qf.
Hypothesis Ti : rowTies M c Hf qf.
Lemma k7 : 7<=ka<=ka. Proof. clear - K. lia. Qed.
Lemma cM : c<M. Proof. exact (proj2 (proj2 (proj2 (proj2 Ch)))). Qed.
Lemma quota j : qf j<=3. Proof. exact (proj1 (proj2 Sz) j). Qed.
Lemma row_profile k z : dscG k (S z)=profile k z.
Proof.
 destruct z as [|z];[|reflexivity]. rewrite lin3e584_row.profile_zero. reflexivity.
Qed.
Lemma facts_row j : j<=M -> dlam (ds j)=lamT (S (S j)) /\ rapid (ds j) /\ linedUp (ds j) /\ compatible (ds j) /\ dh (ds j)<=4*ka+20.
Proof.
 intro H. assert (K3:3<=ka) by (clear - K;lia). pose proof (proj1 k7) as K7.
 split;[exact (proj1 (lin3xt3_lrows.coords n j))|].
 destruct j as [|z].
 - split;[exact (lin3h78_wide.rapid_e4 ka 0 K3)|].
   split;[exact (lin3h85_turn.lined_e4 ka 0 K7)|].
   split;[exact (lin3h85_turn.compatible_e4 ka 0 K3)|]. change (dh (ds 0)) with (ka+9). clear - K. lia.
 - rewrite (row_profile ka z). assert (Zk:z<=ka) by (clear - H EM;lia).
   destruct (lin3e658_general.broad_profile ka z K7 Zk) as (_ & Ra & _).
   split;[exact Ra|]. split;[exact (lin3e695_line.profiles_lined ka z K7 Zk)|].
   split;[exact (proj2 (proj2 (lin3e648_wide.profiles ka z K7 Zk)))|].
   change (dh (profile ka z)) with (lin3e270_range.span ka (lin3e584_row.rowIndex z)).
   unfold lin3e270_range.span,lin3e584_row.rowIndex. clear - K Zk. lia.
Qed.
Lemma size j : j<=195+ka -> Pnx (dP (ds j))=dP (ds (S j)).
Proof. intro H. exact (eq_sym (proj1 (lin3ex6u_c_x03_v_i35_ten.dsc_chain ka j K H))). Qed.
Lemma link j i : j<=195+ka -> childClock (ds j) (bT j) i=rowIn (ds (S j)) (bT (S j)) i.
Proof. intro H. symmetry. exact (lin3i35_chain.clock_link (ds j) (ds (S j)) (bT j) i (lin3ex6u_c_x03_v_i35_ten.dsc_chain ka j K H)). Qed.
Lemma chain_two : lin3e41_tow.ChD d2 (ds 0).
Proof. exact (lin3e41_fin.ch34_K ka 80 80 0 (ka+9) (S (ka+9)) 0 ltac:(clear - K;lia)). Qed.
Lemma link_two i : childClock d2 amK i=rowIn (ds 0) (bT 0) i.
Proof. symmetry. exact (lin3i35_chain.clock_link d2 (ds 0) amK i chain_two). Qed.
Lemma compatible_two : compatible d2.
Proof.
 split;[exact (lin3e579_speed.scale_even 1)|].
 split;[change (dc d2) with (lin3e40_l3.c3h ka);change (dh d2) with (ka+7);unfold lin3e40_l3.c3h,lin3e39_inst.c3K;apply Z.mod_pos_bound;apply lin3e9_inv.mZ_pos|].
 unfold lin3e573_order.capital,lin3e27_geo.vL. change (dlam d2) with (lamT 1). change (dkap d2) with (kapT ka 1).
 change (dc d2) with (lin3e40_l3.c3h ka). change (dh d2) with (ka+7).
 rewrite Z.add_comm. exact (lin3e41_fin.hres3_T ka ltac:(clear - K;lia)).
Qed.
Lemma below_two : Pnx (upperP ka)=dP d2.
Proof. exact (eq_sym (lin3h87_two.e2_next ka)). Qed.
Lemma call_all v : v<m -> callG n v=rowIn d2 amK v.
Proof.
 intro H. assert (E:ka-4=n) by (unfold level;clear;lia).
 pose proof (lin3ex6u_c_i37_inst.call_input ka 80 80 0 v k7 (Lim (4*S (S v)+3) ltac:(clear - H;lia))) as X. rewrite E in X. exact X.
Qed.
Lemma rect j : j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) (5+2*Hf j).
Proof. exact (lin3xt3_lrows.rects n M m h2x q2 c Hf qf e2 e K EM Lf Lim Ch Nm j). Qed.
Definition rect_u := lin3xt3_lrows.rect_twod n M m h2x q2 c Hf qf e2 e K Lim Ch Nm.
Definition tolls_u := lin3xt3_lrows.tolls n M m h2x q2 c Hf qf e2 e K EM Lf Lim Ch Nm.
Definition toll_u := lin3xt3_lrows.toll_two n M m h2x q2 c Hf qf e2 e K Lim Nm.
Lemma base j : childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j) 0=bT j.
Proof. exact (eq_sym (lin3i27_grow.baseT_low n d2 ds j)). Qed.
Lemma late j : j<=c -> 8*ka+400<=Hf j /\ thirdDate (Hf j)+qf j<Mj j.
Proof.
 intro J. split;[pose proof (proj2 (proj2 (proj2 Sz)) j J) as H;clear - H;lia|].
 destruct j as [|i];[exact (proj1 (proj2 Ch))|]. exact (proj1 (proj2 (proj2 (proj2 Ch))) i J).
Qed.
Lemma two_late : 8*ka+400<=h2x /\ thirdDate h2x+q2<m.
Proof. split;[pose proof (proj1 (proj2 (proj2 Sz))) as H;clear - H;lia|exact (proj1 Ch)]. Qed.
Lemma two_size : dh d2<=4*ka+20. Proof. change (dh d2) with (ka+7). clear - K. lia. Qed.
Lemma two_rapid : rapid d2. Proof. exact (lin3e318_three.middle_rapid ka 80 80 0 ltac:(clear - K;lia)). Qed.
Lemma two_money : (4*dM d2<=4^Z.of_nat (dP d2))%Z.
Proof.
 change (4*((4^Z.of_nat (lin3e38_lvl.PL ka 2)-(12*Z.of_nat (lin3e38_lvl.PL ka 2)+16))/4)<=4^Z.of_nat (lin3e38_lvl.PL ka 2))%Z.
 pose proof (Z.mul_div_le (4^Z.of_nat (lin3e38_lvl.PL ka 2)-(12*Z.of_nat (lin3e38_lvl.PL ka 2)+16)) 4 ltac:(clear;lia)) as A. clear - A. lia.
Qed.
Lemma row_money j : (4*dM (ds j)<=4^Z.of_nat (dP (ds j)))%Z.
Proof.
 destruct j as [|j];[|rewrite row_profile;exact (lin3f59_rows.profile_money ka j)].
 change (4*((4^Z.of_nat (lin3e38_lvl.PL ka 3)-(12*Z.of_nat (lin3e38_lvl.PL ka 3)+16))/4)<=4^Z.of_nat (lin3e38_lvl.PL ka 3))%Z.
 pose proof (Z.mul_div_le (4^Z.of_nat (lin3e38_lvl.PL ka 3)-(12*Z.of_nat (lin3e38_lvl.PL ka 3)+16)) 4 ltac:(clear;lia)) as A. clear - A. lia.
Qed.
Lemma two_rect : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (8+4*h2x+q2) (5+2*h2x).
Proof. exact rect_u. Qed.
Lemma two_age : S (dh d2)<=lin3e579_speed.speed 1*(x2-x2/2).
Proof. exact (age_all ka d2 1 h2x q2 two_size (proj1 two_late)). Qed.
Lemma two_big : 2*(8*ka+64+8*1)<=x2.
Proof. pose proof (proj1 two_late) as A. unfold thirdDate. clear - A. lia. Qed.
Local Notation goodAt d y := (lin3e774_residue.middle (dP d) y -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) y)).
Lemma two_good : goodAt d2 (rowPrice d2 amK x2).
Proof.
 apply (lin3e786_good.second_good ka (rowPrice d2 amK x2) ltac:(clear - K;lia)).
 pose proof (lin3i37_row.marked_age d2 amK x2 1 (proj1 rect_u) compatible_two eq_refl two_age) as Mk.
 exact (Mk x2 (x2/2) (le_n _) (le_n _)).
Qed.
Lemma row_age j : j<=c -> S (dh (ds j))<=lin3e579_speed.speed (S (S j))*(thirdDate (Hf j)+qf j-(thirdDate (Hf j)+qf j)/2).
Proof.
 intro J. pose proof cM as CM. destruct (late j J) as [Big Lt]. destruct (facts_row j ltac:(clear - J CM;lia)) as (_ & _ & _ & _ & Dh). exact (age_all ka _ _ _ _ Dh Big).
Qed.
Lemma row_big j : j<=c -> 2*(8*ka+64+8*S (S j))<=thirdDate (Hf j)+qf j.
Proof. intro J. pose proof cM as CM. pose proof (proj1 (late j J)) as A. unfold thirdDate. clear - A J CM EM. lia. Qed.
Lemma three_good : 0<=c -> goodAt (ds 0) (rowPrice (ds 0) (bT 0) (thirdDate (Hf 0)+qf 0)).
Proof.
 intro J. pose proof cM as CM. destruct (facts_row 0 (Nat.le_0_l _)) as (L & Ra & Li & Co & Dh). set (x:=thirdDate (Hf 0)+qf 0).
 apply (lin3e774_third.third_good ka (rowPrice (ds 0) (bT 0) x) ltac:(clear - K;lia)).
 pose proof (lin3i37_row.marked_age (ds 0) (bT 0) x 2 (proj1 (lin3xt3_lrows.rects n M m h2x q2 c Hf qf e2 e K EM Lf Lim Ch Nm 0 (Nat.le_0_l _))) Co L (row_age 0 J)) as Mk.
 specialize (Mk x (x/2) (le_n _) (le_n _)). assert (E1:dh (ds 0)=ka+9) by reflexivity. rewrite E1 in Mk. assert (E2:forall a:Z,a=dc (ds 0) -> a=dc (e4 ka 0)) by (intros a Ha;exact Ha). apply E2 in Mk. clear - Mk.
 assert (E3:forall d r v,rowPrice d r v=lin3e573_order.valueAt d r v (v/2)) by reflexivity. rewrite E3. revert Mk. generalize (lin3e573_order.valueAt (ds 0) (bT 0) x (x/2)). intros y Mk. rewrite Mk. unfold lin3h36_four.e4,lin3e41_fin.d4K,lin3e41_tow.dc. reflexivity.
Qed.
Definition due_t := lin3xt3_lrows.due_two n M m h2x q2 c Hf qf e2 e K Lim Ch Nm.
Definition due_r := lin3xt3_lrows.due_row n M m h2x q2 c Hf qf e2 e K EM Lf Lim Ch Nm.
Lemma row_good j : j<=c -> e j=true -> qf j=1 -> goodAt (ds j) (rowPrice (ds j) (bT j) (thirdDate (Hf j)+qf j)).
Proof.
 intros J E Q. destruct j as [|i];[exact (three_good J)|]. destruct (due_r (S i) J E) as (_ & [(_ & _ & _ & _ & [X|X])|([X|X] & _)]).
 - exfalso. clear - X. lia.
 - intro Mi. destruct (no_middle _ _ X Mi).
 - rewrite Q in X. discriminate X.
 - rewrite Q in X. discriminate X.
Qed.
Definition zero_u := lin3xt3_lrows.under_two n M m h2x q2 c Hf qf e2 e K Lim Ch Nm.
Lemma first_u : exists jT,jT+1<=lin3xt3_lcut.dateOf e2 x2/2 /\ (tollL (dP d2)<=lin3e573_order.valueAt d2 amK (lin3xt3_lcut.dateOf e2 x2) jT)%Z.
Proof.
 destruct (lin3xt3_lrows.first_two1 n M m h2x q2 c Hf qf e2 e K Nm) as (jT & A & B). exists jT. split;[exact A|].
 pose proof (lin3xt3_lrows.base_two n m K Lim) as E. rewrite lam3_T,(kap3K_T ka) in E. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 change (dt2 h2x q2) with x2 in A,B. revert A B. generalize (lin3xt3_lcut.dateOf e2 x2). intros u A B.
 apply (lin3i43_cut.toll_at d2 amK u jT (lin3h68_price.basePriceL true ka) (proj1 rect_u)).
 - rewrite Ep. exact (lin3e38_lvl.regPL ka 2 ltac:(clear - K;lia)).
 - rewrite El. exact (lin3e40_w4.lamT_ge 1).
 - rewrite El,Ek,Ep. exact (lin3i40_toll.kap_const ka 1 ltac:(clear - K;lia)).
 - pose proof (Nat.Div0.div_le_upper_bound u 2 u ltac:(clear;lia)) as Hd. clear - A Hd. lia.
 - rewrite El,Ek. exact E.
 - rewrite El,Ep. exact B.
Qed.
Lemma first_r j : j<=c -> exists jT,jT+1<=lin3xt3_lcut.dateOf (e j) (thirdDate (Hf j)+qf j)/2 /\ (tollL (dP (ds j))<=lin3e573_order.valueAt (ds j) (bT j) (lin3xt3_lcut.dateOf (e j) (thirdDate (Hf j)+qf j)) jT)%Z.
Proof.
 intro J. pose proof cM as CM. assert (JM:j<=M) by (clear - J CM;lia).
 destruct (lin3xt3_lrows.firsts1 n M m h2x q2 c Hf qf e2 e K Nm j J) as (jT & A & B). exists jT. split;[exact A|].
 pose proof (lin3xt3_lrows.row_base n M m h2x q2 c Hf qf e2 e K EM Lf Lim Ch Nm j JM) as E. destruct (lin3xt3_lrows.coords n j) as (El & Ek & Ep).
 change (dt Hf qf j) with (thirdDate (Hf j)+qf j) in A,B. revert A B. generalize (lin3xt3_lcut.dateOf (e j) (thirdDate (Hf j)+qf j)). intros u A B.
 apply (lin3i43_cut.toll_at (ds j) (bT j) u jT (lin3ex6u_y01h_rows.rowW ka j) (proj1 (lin3xt3_lrows.rects n M m h2x q2 c Hf qf e2 e K EM Lf Lim Ch Nm j JM))).
 - rewrite Ep. exact (lin3e38_lvl.regPL ka (S (S (S j))) ltac:(clear - K;lia)).
 - rewrite El. exact (lin3e40_w4.lamT_ge (S (S j))).
 - rewrite El,Ek,Ep. exact (lin3i40_toll.kap_const ka (S (S j)) ltac:(clear - K;lia)).
 - pose proof (Nat.Div0.div_le_upper_bound u 2 u ltac:(clear;lia)) as Hd. clear - A Hd. lia.
 - rewrite El,Ek. exact E.
 - rewrite El,Ep. exact B.
Qed.
(* ONE UNPAID ROW, ANY INDEX i: from its rectangle and its facts to a row of cutsV *)
Lemma one_due (i:nat) d W xs h q mm P0 g i0 : (i<=ka)%nat -> dlam d=lamT i -> dkap d=kapT ka i -> dP d=lin3e38_lvl.PL ka (S i) -> lin3x17_row.rowRect d W xs (8+4*h+q) (5+2*h) -> rapid d -> linedUp d -> compatible d ->
 (4*dM d<=4^Z.of_nat (dP d))%Z -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> 2*(8*ka+64+8*i)<=thirdDate h+q ->
 S (thirdDate h+q)<mm -> lin3xt3_lrows.dueKind i0 d (xs O) (thirdDate h+q) q -> (q=1 -> goodAt d (rowPrice d (xs O) (thirdDate h+q))) -> (tollL (dP d)<=rowPrice d (xs O) (S (thirdDate h+q)))%Z ->
 (exists jT,jT+1<=S (thirdDate h+q)/2 /\ (tollL (dP d)<=lin3e573_order.valueAt d (xs O) (S (thirdDate h+q)) jT)%Z) ->
 P0=dP d -> (forall v,v<mm -> g v=rowIn d (xs O) v) ->
 lin3xt3_lcut.oneRow P0 g d (xs O) h mm mm (d,xs O,S (thirdDate h+q),mm,lin3xt3_lcut.dueOf d (xs O) (thirdDate h+q)).
Proof.
 intros I El Ek Ep R Ra Li Co Mny Ag Bg Lt2 Du Gd Tl (jT & J1 & T1) EP Eg. pose proof (proj1 k7) as K7. right.
 destruct Du as [(Q & Edg & Cp & Lw & _)|(Q & Cp)].
 - right. rewrite (lin3xt3_lcut.due_even d _ h q Q). specialize (Gd Q). subst q.
   exact (lin3xf4_two.shape_u ka i d W xs h mm jT K7 I El Ek Ep R Ra Li Co Mny Ag Bg Lt2 Edg Gd Lw Tl (conj J1 T1) [] P0 g h mm [] EP Eg (le_n _) (lin3w09_cut.cl_nil _ _ h h (le_n _))).
 - left. rewrite (lin3xt3_lcut.due_odd d _ h q Q).
   exact (lin3xt3_ltwo.shape_x ka i d W xs h q mm jT K7 I El Ep Q R Ra Li Co Ag Bg Lt2 Cp Tl (conj J1 T1) [] P0 g h mm [] EP Eg (le_n _) (lin3w09_cut.cl_nil _ _ h h (le_n _))).
Qed.
Lemma one_r j P g : j<=c -> P=dP (ds j) -> (forall v,g v=rowIn (ds j) (bT j) v) -> lin3xt3_lcut.oneRow P g (ds j) (bT j) (Hf j) (Mj j) (Mj j) (cutRow j).
Proof.
 intros J EP Eg. pose proof cM as CM. assert (JM:j<=M) by (clear - J CM;lia). destruct (late j J) as [Big Lt]. destruct (facts_row j JM) as (L & Ra & Li & Co & Dh).
 pose proof (tolls_u j J) as Tl. pose proof (first_r j J) as Fi. unfold cutRowE. destruct (e j) eqn:E.
 - destruct (due_r j J E) as (Dl & Du). pose proof (row_good j J E) as Gd. pose proof (rect j JM) as R. destruct (lin3xt3_lrows.coords n j) as (El & Ek & Ep).
   cbn [lin3xt3_lcut.dateOf lin3xt3_lcut.wordOf] in *. change (dt Hf qf j) with (thirdDate (Hf j)+qf j) in Dl,Du,Tl. cbn [lin3xt3_lcut.dateOf] in Tl. rewrite <-(base j) in Du,Gd,Tl,Fi,Eg |- *.
   exact (one_due (S (S j)) (ds j) _ _ (Hf j) (qf j) (Mj j) P g _ ltac:(clear - JM EM;lia) El Ek Ep R Ra Li Co (row_money j) (row_age j J) (row_big j J) ltac:(clear - Dl;lia) Du Gd Tl Fi EP (fun v _=>Eg v)).
 - left. cbn [lin3xt3_lcut.dateOf lin3xt3_lcut.wordOf]. cbn [lin3xt3_lcut.dateOf] in Tl.
   exact (lin3ex6u_c_w09_rect.ck_paidL P g (ds j) (bT j) _ _ _ _ [] (Hf j) (Hf j) (Mj j) (Mj j) (S (S j)) (qf j) []
    (rect j JM) (base j) EP (fun v _=>Eg v) (lin3w09_cut.cl_nil _ _ _ _ (le_n _)) (quota j) (le_n _) (le_n _)
    L Ra Li Co (age_all ka _ _ _ _ Dh Big) Tl Lt (le_n _)).
Qed.
Lemma one_u : lin3xt3_lcut.oneRow (Pnx (upperP ka)) (callG n) d2 amK h2x m m (d2,amK,lin3xt3_lcut.dateOf e2 x2,m,lin3xt3_lcut.wordOf e2 d2 amK h2x q2).
Proof.
 destruct two_late as [Big Lt]. pose proof toll_u as Tl. pose proof first_u as Fi. pose proof due_t as Du. pose proof two_rect as Re. pose proof two_age as Ag. pose proof two_big as Bg. pose proof two_good as Gd. pose proof rect_u as Ru. pose proof (proj1 Sz) as Q3. clear Nm. destruct e2;cbn [lin3xt3_lcut.dateOf lin3xt3_lcut.wordOf] in *.
 - destruct (Du eq_refl) as (Dl & Dk). clear Du. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). change (dt2 h2x q2) with x2 in Dl,Dk,Tl.
   exact (one_due 1 d2 _ (fun u:nat=>@lin3h22_values.amountAt true ka u) h2x q2 m _ _ 0 ltac:(clear - K;lia) El Ek Ep Re two_rapid (lin3i37_inst.lined_d3 ka 80 80 0 (proj1 k7)) compatible_two two_money Ag Bg Dl Dk (fun _=>Gd) Tl Fi below_two call_all).
 - left. exact (lin3ex6u_c_w09_rect.ck_paidL _ _ d2 amK _ _ _ _ [] h2x h2x m m 1 q2 []
    Ru eq_refl below_two call_all (lin3w09_cut.cl_nil _ _ _ _ (le_n _)) Q3 (le_n _) (le_n _)
    eq_refl two_rapid (lin3i37_inst.lined_d3 ka 80 80 0 (proj1 k7)) compatible_two (age_all ka d2 1 _ _ two_size Big) Tl Lt (le_n _)).
Qed.
Lemma cutsC a : forall i P g, i+a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) -> lin3xt3_lcut.cutsV P g (rowsC n d2 ds i a) (Mj (S c)) (Mj i) (Mj i) (wordC i a).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=S c) by (clear - Ei;lia). subst i. apply lin3xt3_lcut.cv_nil. apply le_n.
 - assert (J:i<=c) by (clear - Ei;lia). assert (J95:i<=195+ka) by (clear - J CM EM K;lia).
   exact (lin3xt3_lcut.cv_row P g (ds i) (bT i) (rowsC n d2 ds (S i) a) (Mj (S c)) (Hf i) (Mj i) (Mj i) (cutRow i) (wordC (S i) a) (one_r i P g J EP Eg)
    (IH (S i) _ _ ltac:(clear - Ei;lia) (size i J95) (fun v=>link i v J95))).
Qed.
Lemma cuts_all : lin3xt3_lcut.cutsV (Pnx (upperP ka)) (callG n) ((d2,amK)::rowsC n d2 ds 0 (S c)) (Hf c) m m wsAll.
Proof. exact (lin3xt3_lcut.cv_row _ _ d2 amK (rowsC n d2 ds 0 (S c)) (Hf c) h2x m m _ (wordC 0 (S c)) one_u (cutsC (S c) 0 _ _ eq_refl (eq_sym (proj1 chain_two)) link_two)). Qed.
Lemma towerC a : forall i P g, i+S a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) ->
 towerV (rowsC n d2 ds i (S a)) P g (Mj i) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Mj (S c)).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=c) by (clear - Ei;lia). subst i. destruct (late c (le_n _)) as [Big Lt].
   apply (lin3ex6u_c_i37_inst.tv_rect' (ds c) (bT c) _ _ _ _ _ _ _ (Mj c) (Hf c) _ _ _ (rect c (Nat.lt_le_incl _ _ CM)) (base c) EP (fun v _=>Eg v));
   [clear - Lt;lia|clear;lia|clear;lia|]. apply lin3i36_visit.tv_nil. apply le_n.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia). destruct (late i J) as [Big Lt].
   apply (lin3ex6u_c_i37_inst.tv_rect' (ds i) (bT i) _ _ _ _ _ _ _ (Mj i) (Hf i) _ _ _ (rect i JM) (base i) EP (fun v _=>Eg v));
   [clear - Lt;lia|clear;lia|clear;lia|].
   exact (IH (S i) _ _ ltac:(clear - Ei;lia) (size i J95) (fun v=>link i v J95)).
Qed.
Lemma tower_u : towerV ((d2,amK)::rowsC n d2 ds 0 (S c)) (Pnx (upperP ka)) (callG n) m (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Hf c).
Proof.
 destruct two_late as [Big Lt].
 apply (lin3ex6u_c_i37_inst.tv_rect' d2 amK _ _ _ _ _ _ _ m h2x _ _ _ rect_u eq_refl below_two call_all);
  [clear - Lt;lia|unfold lin3ex6u_y01h_rows.U2;clear;lia|unfold lin3ex6u_y01h_rows.K2;clear;lia|].
 exact (towerC c 0 _ _ eq_refl (eq_sym (proj1 chain_two)) link_two).
Qed.
Lemma visits_all FbN : visitsV (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Hf c) (stackV (callV n FbN) ((d2,amK)::rowsC n d2 ds 0 (S c))).
Proof.
 apply (lin3i36_visit.tower_visits _ _ _ _ _ _ _ _ tower_u).
 exact (lin3x24_calls.call_visitsV n (4*m+11) (proj1 k7) Lim Room FbN m (le_n _)).
Qed.
Lemma tie_at j : c<=j<M -> Hf j=dt Hf qf (S j). Proof. exact (proj1 Ti j). Qed.
Lemma tie_count a : forall i, i+a=M -> c<i -> 13*4^(S a)-3+lin3i37_bridge.tcnt (ten i (S a)) (qsj i (S a))=dt Hf qf i.
Proof.
 induction a as [|a IH];intros i Ei Ci.
 - assert (i=M) by (clear - Ei;lia). subst i. cbn [lin3i37_inst.rowsTen qsL lin3i37_bridge.tcnt tl hd]. unfold lin3ex6u_y01h_rows.dt,thirdDate. rewrite (proj1 (proj2 Ti)).
   change (13*4^1-3) with 49. clear. lia.
 - pose proof (IH (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(tie_at i ltac:(clear - Ei Ci;lia)) in E.
   change (lin3i37_bridge.tcnt (ten i (S (S a))) (qsj i (S (S a)))) with (4*lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))+qf i).
   unfold lin3ex6u_y01h_rows.dt,thirdDate. rewrite (Nat.pow_succ_r' 4 (S a)). pose proof (Nat.pow_nonzero 4 (S a) ltac:(discriminate)) as N. revert E N.
   generalize (lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))) (4^S a) (Hf i) (qf i). clear. intros. lia.
Qed.
Lemma ties_ok a : forall i P g, i+a=M -> c<i -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) ->
 lin3i37_bridge.tieOK (ten i (S a)) (qsj i (S a)) P g (13*4^(S a)-3).
Proof.
 induction a as [|a IH];intros i P g Ei Ci EP Eg.
 - assert (i=M) by (clear - Ei;lia). subst i. rewrite <-(lin3i37_inst.third_ten 0).
   destruct (lin3ex6u_c_x03_v_i35_ten.tower_ten n 80 80 0 80 K I I Lf) as (_ & T & _).
   assert (E6:ka-6=M) by (clear - EM;lia). rewrite E6 in T.
   destruct (T M (le_n _)) as (RA & Pay & _). rewrite Nat.sub_diag in Pay.
   change (3*4^0-3+4^0*10) with 10 in Pay.
   cbn [lin3i37_inst.rowsTen qsL lin3i37_bridge.tieOK lin3i37_bridge.tcnt tl hd].
   split;[exact EP|]. split;[reflexivity|]. split;[exact Eg|]. split;[exact RA|].
   split;[intros v Hv;apply Pay;change (13*4^0-3+0) with 10 in Hv;exact Hv|].
   split;[exact (quota M)|]. split;[|exact I].
   pose proof (rect M (le_n _)) as R. rewrite (proj1 (proj2 Ti)) in R. rewrite <-(base M).
   intros v Hv. change (13*4^0-3+0) with 10 in Hv. unfold thirdDate in Hv.
   apply (lin3ex6u_c_h50_bridge.rect_fund (ds M) _ _ _ _ R v);[clear - Hv;lia|].
   pose proof (quota M) as Q. assert (V:v<=51) by (clear - Hv Q;lia).
   apply (Nat.le_trans _ (51/2));[apply Nat.Div0.div_le_mono;exact V|]. apply Nat.leb_le. reflexivity.
 - rewrite <-(lin3i37_inst.third_ten (S a)).
   pose proof (tie_count a (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(tie_at i ltac:(clear - Ei Ci;lia)) in E.
   assert (Ji:i<=M) by (clear - Ei;lia). assert (J95:i<=195+ka) by (clear - Ji EM K;lia).
   pose proof (rect i Ji) as R. rewrite <-E in R.
   exact (lin3ex6u_c_i37_inst.tie_step (ds i) (bT i) (13*4^(S a)-3) (lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))) (qf i) (ten (S i) (S a)) (qsj (S i) (S a)) P g _ _ _ _ _
    R (base i) EP eq_refl Eg eq_refl (quota i) (le_n _) (le_n _)
    (IH (S i) _ _ ltac:(clear - Ei;lia) ltac:(clear - Ci;lia) (size i J95) (fun v=>link i v J95))).
Qed.
Definition ltAll : rowsT := ten (S c) (M-c).
Definition qsAll : list nat := qsj (S c) (M-c).
Definition lcAll : rowsT := cutL n d2 ds 0 (S c) (M-c).
Lemma index_all : 13*4^(M-c)-3+lin3i37_bridge.tcnt ltAll qsAll=Hf c.
Proof.
 pose proof cM as CM. unfold ltAll,qsAll. replace (M-c) with (S (M-S c)) by (clear - CM;lia).
 rewrite (tie_count (M-S c) (S c) ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c)). symmetry. exact (tie_at c (conj (le_n _) CM)).
Qed.
Theorem orbit_all : lin3xt3_lroot.midOrbitV n m 80 lcAll ltAll qsAll (13*4^(M-c)-3) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) wsAll.
Proof.
 split;[|unfold lin3ex6_mid.late;rewrite index_all;pose proof (proj2 (proj2 (proj2 Sz)) c (le_n _)) as A;pose proof two_late as B;unfold thirdDate in B;clear - A B;lia].
 pose proof cM as CM. unfold lin3xt3_lroot.midOrbitV0. cbv zeta. replace (ka-6) with M by (clear - EM;lia). rewrite index_all.
 assert (EL:S M=S c+(M-c)) by (clear - CM;lia).
 unfold lcAll at 3 4 6 7. rewrite !cut_rows. fold lcAll.
 split;[rewrite lin3i37_inst.moved_ten,EL;exact (cut_split n d2 ds (S c) 0 (M-c))|].
 split;[split;[unfold lcAll;rewrite cut_bot,<-EL;reflexivity|exact (cut_aligned n d2 ds (S c) 0 (M-c))]|].
 split;[|split;[unfold lcAll;rewrite cut_len,(size c ltac:(clear - CM EM K;lia));exact (lin3i34_ten.dsc_size ka (S c))|]].
 { cbn [lin3i38_kept.topP]. clear Nm Ti Sz. change (rowsC n d2 ds 0 (S c)) with ((ds 0,bT 0)::rowsC n d2 ds 1 c).
   assert (G:forall a i P,lin3i38_kept.topP P ((ds i,bT i)::rowsC n d2 ds (S i) a)=Pnx (dP (ds (i+a)))).
   { induction a as [|a IH];intros i P;[rewrite Nat.add_0_r;reflexivity|]. replace (i+S a) with (S i+a) by (clear;lia). exact (IH (S i) (Pnx (dP (ds i)))). }
   exact (G c 0 _). }
 split;[unfold lcAll,ltAll;rewrite cut_len,ten_len;clear - CM;lia|].
 split;[pose proof index_all as X;pose proof (proj2 (proj2 Ti)) as Y;clear - X Y;lia|].
 split;[exact visits_all|].
 split;[unfold ltAll,qsAll;replace (M-c) with (S (M-S c)) by (clear - CM;lia);
   exact (ties_ok (M-S c) (S c) _ _ ltac:(clear - CM;lia) (Nat.lt_succ_diag_r c) (size c ltac:(clear - CM EM K;lia)) (fun v=>link c v ltac:(clear - CM EM K;lia)))|].
 split;[exact Lim|]. split;[exact Room|].
 exact cuts_all.
Qed.
End Orbit.
