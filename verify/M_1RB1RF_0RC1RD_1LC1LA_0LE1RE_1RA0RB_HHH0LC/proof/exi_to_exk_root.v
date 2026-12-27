(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path
 e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk
 e313_to_e593_input e318_to_e675_turn e343_to_e695_law e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit
 e51_to_e93_frz e547_to_h17_limit e650_to_xv4_visit e678_to_e716_rear e679_to_e695_base e708_to_x04_series e714_to_x04_gap e732_to_v12_mid
 e734_to_x03_tape e736_to_x05_slot e74_to_e196_spill e766_to_xt2_walk e775_law_to_law e775_to_xu2_fall e84_to_e714_step exk_to_xt9_core
 f14_to_v07_marg f14_to_v16_word f17_to_h93_rows i24_to_x05_three w22_to_xh1_guard.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3exi_root.
(* The lean root law off the line.  Any level (regular or child frame, irr = false), any odd root date (1 or 3 mod 4), contact x under the toll with
   4 (toll - x) + 12 <= six P (to leading order 26/3 4^P <= x < 32/3 4^P). The conclusion has the form rootAtB. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e573_order
 lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free
 lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
Local Notation contact := lin3x05_guard.contact.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3exi_walk.leanRear secondOut lin3e540_touch.atDate.
Definition roomy k : Prop := (contact k<tollL (upperP k) /\ lin3xe3_num.overrun (upperP k) (contact k)<=0)%Z.
Lemma odd_four C : C mod 2=1 -> C mod 4=1 \/ C mod 4=3.
Proof.
 intro O. pose proof (Nat.div_mod C 4 ltac:(lia)) as A. pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)) as B. lia.
Qed.
Lemma slots_six k C : 6<=k -> 12<=C -> C mod 2=1 -> exists m a b,slots k C=(m,sixGap (upperP k),a,b).
Proof.
 intros K L O. destruct (odd_four C O) as [M|M].
 - do 3 eexists. exact (lin3v10_slot.slots_one k C L M).
 - do 3 eexists. exact (lin3i24_root.third_slots k C ltac:(lia) L M).
Qed.
Lemma room_over P x : 976<=P -> (lin3xe3_num.overrun P x<=0)%Z -> (AP P<x)%Z.
Proof.
 intros B H. destruct (lin3xe3_num.scales P B) as (w & EX & Pw & L0 & _). pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0. pose proof (lin3e108_end.AP_UKg P ltac:(lia)) as A0.
 pose proof (lin3xe3_num.kap_small P) as K0. unfold lin3xe3_num.overrun in H. rewrite lin3xe3_num.six_val,!lin3xe3_num.toll_U in H. lia.
Qed.
End lin3exi_root.

Module lin3exi_bottom.
(* the fold reading of the lean rear off the line, contact 8.67 X <= x <= 10.66 X (X = 4^P), any drop scale K >= P-5.
   Date 3 mod 4 (fee and word behind train P): front FE -> F1, size + 4P+10.
   Date 1 mod 4 (fee, no word): front FE -> FV, size + 2P+7. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick
 lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link.
Local Opaque p4 BQ.
Lemma pow_low P j : P<=j+6 -> 10<=P -> (4096*p4 (P-10)<=4*p4 j*4)%Z.
Proof.
 intros H T. rewrite !p4_eq. replace (4096*4^Z.of_nat (P-10))%Z with (4^Z.of_nat (P-4))%Z.
 - replace (4*4^Z.of_nat j*4)%Z with (4^Z.of_nat (j+2))%Z.
   + apply Z.pow_le_mono_r;lia.
   + rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 2)%Z with 16%Z. lia.
 - replace (Z.of_nat (P-4)) with (6+Z.of_nat (P-10))%Z by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Lemma pow_ten P : 10<=P -> (p4 P=1048576*p4 (P-10))%Z.
Proof.
 intro T. rewrite !p4_eq. replace (Z.of_nat P) with (10+Z.of_nat (P-10))%Z at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Lemma six_rng P j : 976<=P -> P<=j+6 -> j<=P -> (p4 (P-10)<=Z.of_N (sixGap j)<=64*p4 P)%Z.
Proof.
 intros B L H. pose proof (pow_low P j L ltac:(lia)) as A. pose proof (pow_ten P ltac:(lia)) as T.
 pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E. rewrite lin3xe3_num.six_val.
 assert (M:(p4 j<=p4 P)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 assert (Pos:(1<=p4 (P-10))%Z) by (rewrite p4_eq;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P-10)) ltac:(lia) ltac:(lia));lia). lia.
Qed.
Fixpoint endRes (b:nat) (gs:list N) : nat := match gs with [] => b | g::t => endRes (rN g) t end.
Lemma endRes_snoc gs g : forall b,endRes b (gs++[g])=rN g.
Proof. induction gs as [|a gs IH];intro b;[reflexivity|]. exact (IH _). Qed.
Lemma marks r X h V gs : (1<=r)%Z -> (64<=X)%Z -> (V<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,64<=q -> (forall j,j<=length gs -> (BQ (q+j)<=V)%Z) -> margin r X KE h q b s ->
 exists d,vtrain s gs=Some d /\ margin r X KE h (q+length gs) (endRes b gs) d.
Proof.
 intros R Y VX F. induction F as [|g gs Hg F IH];intros q b s Q Co M.
 - exists s. split;[reflexivity|]. cbn [length endRes]. rewrite Nat.add_0_r. exact M.
 - pose proof (Co 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
   destruct (lin3xe3_bottom.mark_any r X h q b s g R M ltac:(lia) Y Q ltac:(lia) ltac:(lia)) as (d & E & D).
   destruct (IH (S q) (rN g) d ltac:(lia)) as (e & E1 & D1).
   + intros j J. replace (S q+j) with (q+S j) by lia. apply Co. cbn [length]. lia.
   + exact D.
   + exists e. cbn [vtrain length endRes]. rewrite E. split;[exact E1|]. replace (q+S (length gs)) with (S q+length gs) by lia. exact D1.
Qed.
Lemma size_facts P : 976<=P -> exists w,(p4 P=1048576*w /\ w=p4 (P-10) /\ 1000000*Z.of_nat P<=w /\ 32*p4 P<=3*lin3e227_upper.tollL P+100*Z.of_nat P /\ 3*lin3e227_upper.tollL P<=32*p4 P+100*Z.of_nat P /\ Z.of_N (sixGap P)=8*p4 P-2)%Z.
Proof.
 intro Big.
 exists (p4 (P-10)). split;[exact (pow_ten P ltac:(lia))|]. split;[reflexivity|].
 pose proof (pow4_L P) as L0. rewrite <-p4_eq,p4S' in L0.
 pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0. pose proof (lin3xe3_num.kap_small P) as K0. rewrite <-lin3xe3_num.toll_U in U0. rewrite lin3xe3_num.six_val.
 split.
 - rewrite p4_eq. replace (Z.of_nat (P-10)) with (14+Z.of_nat (P-24))%Z by lia. rewrite Z.pow_add_r by lia. change (4^14)%Z with 268435456%Z.
   pose proof (lin3e38_lvk.p4_lin (P-24) ltac:(lia)). lia.
 - lia.
Qed.
Section Read.
Variables (P K:nat) (x:Z).
Hypothesis Big : 976<=P.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation g := (Z.to_N (Z.of_N (sixGap P)-4*D-12)).
Definition leadU : list N := sixGap P::lin3e108_l1.leanGs K (P-K-1) t.
Lemma k_low : P<=K+5.
Proof.
 destruct (le_lt_dec P (K+5)) as [H|H];[exact H|exfalso].
 destruct (size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & _).
 pose proof (lin3e108_end.UKg_gen K ltac:(lia)) as U0. pose proof (lin3xe3_num.kap_small K) as K0.
 pose proof (pow4_L K) as L0. rewrite <-p4_eq,p4S' in L0.
 assert (M:(4096*p4 K<=p4 P)%Z).
 { rewrite !p4_eq. change 4096%Z with (4^6)%Z. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 rewrite <-(lin3xe3_num.toll_U P) in Dk. rewrite <-p4_eq in Hi. lia.
Qed.
Lemma rear_shape a b T : trailRuns [sixGap P] (lin3exi_walk.leanRear P x K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
End Read.
End lin3exi_bottom.

Module lin3exk_root.
(* The root step off the line in the short band.  Any level (regular or child frame, irr = false), any odd root date (1 or 3 mod 4),
   root contact x with 352 X < 15 A <= 472 X (X = 4^P, A = 12P+16+4x; to leading order 88/15 < x/X <= 118/15): the visit at the root ends in a shorter child. The conclusion has the form rootAtB. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e8_arith lin3e9_inv lin3e11_inv lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow
 lin3e525_tick lin3e227_upper lin3e15_ucls lin3e570_row lin3e774_residue lin3e38_sz lin3e38_lvl lin3e573_order lin3e594_prefix lin3e668_law
 lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields
 lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3e323_land lin3e664_solid lin3e544_head lin3e530_ledger.
Local Opaque KR AP lin3h15_e504_hist.due.
Lemma short_scan k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 6<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 -> (valueAt d r C m<=AP P)%Z ->
 lin3xd0_row.shortScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F Odd XA0.
 destruct (bottom_ready k K) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact XA0.
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) XA). }
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. exact (Old i ltac:(lia)). }
 assert (Sol:intact d r C m).
 { unfold intact,solid. eapply Forall_impl;[|exact B]. intros v Hv. exact (Gap v Hv). }
 destruct (solid_record d r C m D Sol (proj1 MC)) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x).
 { unfold lastPaid. rewrite NL,trR_last. exact Last. }
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
   replace (S C-1) with C by lia. reflexivity. }
 assert (Ne:newL P a rs<>[]).
 { rewrite NL. intro Z0. pose proof (trR_length (KR P) (List.map gz (passGaps d r C m)) a) as Len.
   rewrite Z0 in Len. discriminate. }
 assert (T:Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (newL P a rs)).
 { rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split.
   - rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
     replace (S C-1) with C by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     split;[exact (Now i ltac:(lia))|].
     exact (bottom_land k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_land k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP.
   pose proof (Now m (le_n _)) as Xm. pose proof (proj1 V) as (_ & _ & _ & LO & _). fold x in Xm. lia.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
(* the two fees the root can carry hold one frozen word *)
Import lin3b1_jump lin3e35_hcr lin3e35_kap.
Local Open Scope Z_scope.
Lemma hold_enough P G a : RegSz P -> lin3e288_reserve.rich P G -> 0<=a -> lin3e776_enough.enoughSlot P (lin3e288_reserve.hold P G a).
Proof.
 intros R Rich A. unfold lin3e288_reserve.rich in Rich. rewrite lin3e93_sweep.p4_eq in Rich.
 pose proof (pow4_L P) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia. pose proof (proj1 R) as Big.
 pose proof (LpN_lin P) as LB.
 unfold lin3e776_enough.enoughSlot,lin3e288_reserve.hold,tollL,gz.
 rewrite (KR_R P R),(UoN_R P R),(KdC_R P R). unfold scale.
 set (X:=4^Z.of_nat P) in *. set (l:=Z.of_N (LpN P)) in *. set (n:=Z.of_nat P) in *.
 assert (J:700*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (256*X*X) with (256*(X*X)) by ring.
 assert (T:forall u v:Z,u<=v -> u<=Z.of_N (Z.to_N v)) by (clear;intros;lia). apply T. lia.
Qed.
Lemma slots_fee k C : (6<=k)%nat -> lin3e548_cut.firstOver k C -> (12<=C)%nat -> (C mod 2=1)%nat ->
 exists g b,slots k C=(markerAt 2 C,sixGap (upperP k),Some g,b) /\ lin3e776_enough.enoughSlot (upperP k) g.
Proof.
 intros K F L O. pose proof (regPL k 1 ltac:(lia)) as R. change (PL k 1) with (upperP k) in R.
 destruct (lin3exi_root.odd_four C O) as [M|M].
 - destruct (lin3x05_slot.slots_step k C K F L M) as (G & a & Rich & A & S1 & _).
   do 2 eexists. split;[exact S1|]. exact (hold_enough _ _ _ R Rich A).
 - pose proof (lin3i24_root.third_slots k C ltac:(lia) L M) as S1. cbv zeta in S1.
   destruct (lin3e722_price.three_prices k C K F L M) as (_ & Y & Z0).
   destruct (lin3e722_price.last_dates C L M) as (D2 & CE).
   replace (S (S (lin3e557_fields.rootAge (S (finalCall C))))) with (markerAt 2 C) in S1
     by (rewrite CE at 1;symmetry;unfold markerAt;apply Nat.div_unique with (r:=0%nat);lia).
   do 2 eexists. split;[exact S1|].
   exact (lin3e776_enough.fee_enough (upperP k) _ _ R (proj1 Y) (proj1 Z0)).
Qed.
Local Opaque lin3xd0_row.shortScan.
End lin3exk_root.
