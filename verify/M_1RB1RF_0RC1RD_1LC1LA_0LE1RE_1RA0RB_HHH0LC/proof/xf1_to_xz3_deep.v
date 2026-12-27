(* 9 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e313_to_e593_input
 e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e565_to_exv_law
 e56_to_e57_ev e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e714_to_x04_gap e715_to_v19_ctwo
 e724_to_f80_f23_bottom e725_space_to_space e72_to_e76_stop e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall
 e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e766_to_xt2_walk e774_to_xf2_cut e774_to_xu8_good e775_law_to_law e775_to_xu2_fall
 e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step ex4_to_xf1_pass ex4_to_xv5_root ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core
 exv_to_exv_rows exv_to_xy0_read f17_to_h93_rows i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face i12_to_w12_guards
 i24_to_x05_three i47_to_v14_pinchs v07_to_xb8_zeron v14_to_v15_turn v15_to_x01_empty v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg
 w22_to_xh1_guard w27_to_xt0_tall x11_to_xx1_num xd0_to_zg_restnum xi2_to_xt2_prod xs7_to_xw4_visit xv7_to_ya4_miss1.
From L3 Require lin3xu2_root lin3z01_wide.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3xf1_root.
(* The root row at visit count S (S q), after a stop that leaves it one visit later than usual: the occupied root (occ_plusA) and the row guard for a
   full root (full_guard2). *)
Import List lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e696_last lin3e41_tow lin3e221_loop
 lin3r_rules lin3e20_zone lin3e699_guard lin3e696_law lin3e671_law lin3e223_place lin3e83_law lin3e504_hist lin3e716_iter lin3b2_rle lin3e91_chain
 lin3e35_kap lin3e705_end lin3e137_cnt lin3e787_site.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation slots := lin3e720_land.slots.
Local Notation AP := lin3e9_unit.AP.
Local Notation contact := lin3x05_guard.contact.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem occ_plusA k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in let h:=wideMarker d r q in
 6<=k -> C mod 2=1 -> (contact k<=AP (dP d))%Z -> 0<wideMarker d r (S q) ->
 S C<q /\ 0<h /\ lin3v13_scan.guardsV d r (S C) (mk2 (S C)) (S (S q)-S C) /\
 (lin3e664_solid.intact d r (S q) h /\ lin3e664_prefix.permit d r (S q) /\ h<=S q /\ lin3e675_zero.fitsRow d r (S q) h /\ lin3e663_drift.forced d r (S q) /\ lin3e716_turn.digitOK d r (S q)).
Proof.
 intros C d r q h K Odd XA Pos.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 pose proof (lin3x01_empty.empty_before k K) as U. fold C q in U.
 destruct (lin3e669_origin.bottom_ready k K) as [V _]. fold d r in V.
 assert (Lq:0<h).
 { destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
   pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as B. unfold h. lia. }
 destruct (lin3x05_guard.occ_layers k K Lq Odd XA) as (Cq & Sw). fold C d r q in Cq,Sw.
 pose proof (Ready (S (q-S C))) as Kp. cbn [lin3e716_iter.savedCount] in Kp.
 replace (S C+S (q-S C)) with (S q) in Kp by lia. replace (S C+(q-S C)) with q in Kp by lia. fold h in Kp.
 split;[exact Cq|]. split;[exact Lq|]. split.
 - replace (S (S q)-S C) with (S (S (q-S C))) by lia.
   intros a A. destruct (Nat.eq_dec a (S (q-S C))) as [E|E];[|exact (Sw a ltac:(lia))].
   subst a. cbv zeta. cbn [lin3e716_iter.savedCount].
   replace (S C+S (q-S C)) with (S q) by lia. replace (S C+(q-S C)) with q by lia. fold h.
   split;[exact Pos|]. split;[exact Kp|].
   split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|]. left. left.
   destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
   pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as B.
   change (lin3e663_rate.retreat 0) with 17 in B. fold h in B. lia.
 - destruct Kp as (M & Fit & Fo & Di & Pe).
   split;[exact (proj1 (proj2 (lin3e664_prefix.usable d r q V)))|]. exact (conj Pe (conj M (conj Fit (conj Fo Di)))).
Qed.
Theorem full_guard2 k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in
 6<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ lin3e259_index.markerAt 2 C<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (lin3e259_index.markerAt 2 C) (S (S q)) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K NF Fu Big Lq Pos Nf Lo Hi.
 destruct (lin3x47_root.full_layers k K Lq NF Fu) as (Cq & Sw0). fold C d r q in Cq,Sw0.
 assert (Case:lin3f18_sweep.seedCase k (S C) (lin3e259_index.markerAt 2 C)) by (right;left;split;[exact NF|split;[exact Fu|split;reflexivity]]).
 destruct (lin3f18_sweep.seed_keep k _ _ K Case) as [_ Ready]. fold C d r in Ready.
 pose proof (Ready (S (q-S C))) as Kp. cbn [lin3e716_iter.savedCount] in Kp.
 replace (S C+S (q-S C)) with (S q) in Kp by lia. replace (S C+(q-S C)) with q in Kp by lia.
 pose proof (lin3x01_empty.layer_plus k (S C) (lin3e259_index.markerAt 2 C) K ltac:(fold q;lia) Sw0 Kp Pos) as Sw. fold d r q in Sw.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (lin3v15_root.root_slots_any k C K F ltac:(lia)) as Bg.
 split;[exact Cq|].
 split;[rewrite lin3x47_root.mk_succ;lia|].
 assert (Et:S (S q)-S C=S (S q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et in *.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (lin3e259_index.markerAt 2 C) (S (S q-S C))=wideMarker d r (S q)).
 { unfold lin3e716_iter.savedCount. replace (S C+(S q-S C)) with (S q) by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact (lin3v13_scan.guards_V _ _ _ _ _ Sw)|].
 split;[exact (lin3e725_tag.emitted_tags d r (S q) (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r (S q));[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r (S q))=(fr,3)).
 { destruct (wideMarker d r (S q));[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
Section Root.

End Root.
End lin3xf1_root.

Module lin3xv7_root.
(* The ladder at the root as a root part, for every rung j: the numbers of its tape at the root (rung_facts), its reading by the next pass (rung_read),
   and the root part casR j in the form of lin3xt2_prod, with its walk at C = 1 mod 4 (rung_walk: one visit or two, contact at most AP). *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
(* The root's numbers, with no price band. *)
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Lemma root_nums k : 6<=k -> rootDate k mod 2=1 -> let P:=upperP k in
 lin3e38_sz.RegSz P /\ lin3e39_sz.ChSz P /\ P mod 4=0 /\ (contact k mod 4=3 /\ 0<=contact k)%Z.
Proof.
 intros K Odd P. pose proof (root_date k K) as F. pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with P in Rg.
 destruct (lin3e669_origin.bottom_ready k K) as [V _].
 pose proof (lin3e669_align.floor_value _ _ (rootDate k) (markerAt 2 (rootDate k)) V ltac:(unfold markerAt;pose proof (Nat.Div0.mul_div_le (rootDate k+1) 2);lia)) as A0.
 change (lin3e38_fin.lo2K k<=contact k)%Z in A0. unfold lin3e38_fin.lo2K in A0.
 split;[exact Rg|]. split;[exact (lin3e39_sz.chPL k 1 ltac:(lia))|]. split.
 { apply Nat.Lcm0.mod_divide. exists (lin3e35_kap.PK k+2). unfold P,upperP,Pnx. lia. }
 split;[|(clear - A0;lia)].
 pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res. change (contact k mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k)%Z in Res.
 pose proof (lin3e38_win.c2K_m4 k ltac:(lia)) as M3. rewrite <-Res in M3.
 pose proof (Z.div_mod (contact k) (lin3e9_inv.mZ (k+5)) ltac:(unfold lin3e9_inv.mZ;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (k+5))) ltac:(lia) ltac:(lia));lia)) as D.
 assert (E:exists e,lin3e9_inv.mZ (k+5)=(4*e)%Z) by (exists (4^Z.of_nat (k+5))%Z;unfold lin3e9_inv.mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 destruct E as (e & E). rewrite E in D,M3. revert D M3. generalize (contact k mod (4*e))%Z (contact k/(4*e))%Z. clear. intros. lia.
Qed.
Local Opaque upperP.
Lemma root_slot k : 6<=k -> rootDate k mod 2=1 -> (contact k<=AP (upperP k))%Z -> exists e a b,lin3xt9_core.ddSlot (upperP k) (contact k) e a b.
Proof.
 intros K Odd Cap. set (C:=rootDate k) in *. set (P:=upperP k) in *. pose proof (root_date k K) as F. fold C in F.
 destruct (lin3exk_root.short_scan k C K F Odd Cap) as (Scan & LP & _). cbv zeta in Scan,LP.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (rs:=lin3e594_prefix.saved d r C (markerAt 2 C)) in *. set (a:=lin3e570_row.rowIn d r C) in *.
 destruct (lin3e669_origin.bottom_ready k K) as [V _]. fold d r in V.
 pose proof (lin3e669_align.floor_value d r C 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r C (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo d) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (lin3xd0_row.cross_short d a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP d)) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & u & b & _ & E0 & CD & _).
 change (lin3e41_tow.dP d) with P in CD,LP. rewrite LP in CD.
 change (lin3e573_order.valueAt d r C (markerAt 2 C)) with (contact k) in CD.
 eexists. exists u,b. exact (conj E0 CD).
Qed.
Lemma p4_scale P : (p4 P=scale P)%Z. Proof. rewrite lin3e93_sweep.p4_eq. reflexivity. Qed.
(* The tape's numbers on rung j. *)
Theorem rung_facts k j : let P:=upperP k in let x:=contact k in 6<=k -> rootDate k mod 2=1 -> k+5+j<P -> j<=P/2 -> (x<=AP P)%Z -> onStrip P j x ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 length ws=j /\ 1<=n<=P /\ q=P-j+(P-n) /\ Forall (lin3xv7_read.markFit P) (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) /\
 lin3xv7_read.markFit P (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P j x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 intros P x K Odd J J2 Cap On. destruct (root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P x in Rg,Ch,M4,X3,X0.
 destruct (root_slot k K Odd Cap) as (e & a & b & Sl). fold P x in Sl.
 pose proof (root_date k K) as F. pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (p4_scale P) in Hf.
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(first [clear - AE Bg Cap J LA NA Odd P X0 X3 x; nia | clear - Bg LA NA P; nia | nia])).
 assert (Lo:(p4 (P/2)+2<=6*Z.of_N (LpN (P-j))+2)%Z).
 { pose proof (lin3e35_hcr.pow4_L (P-j)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono (P/2) (P-j) ltac:(pose proof (Nat.div_mod P 2 ltac:(clear;lia));pose proof (Nat.mod_upper_bound P 2 ltac:(clear;lia));(clear - H J J2 K P;lia))) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-j)). pose proof (lin3e35_kap.LpN_lin (P-j)). (clear - E H0 J K M2 P; lia). }
 pose proof (lin3xu9_visit.slot_visit _ lin3xu9_res.res_good P (k+5) x a b e j (p4 (P/2)+2)%Z (64*p4 (Pnx P))%Z Rg ltac:((clear - K; lia)) J (lin3xu9_cast.fam_windowed P (k+5) x W) Sl On Lo
   ltac:((clear - AE Bg Cap Hf KE LA P x; lia)) ltac:((clear - Bg J K KE LA P Pn Sq X0 X3 x; lia)) ltac:((clear - Bg LA P Pn Sq; lia))) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All) & _). pose proof Fl as (Len & _ & _ & N & Q & _).
 destruct (lin3xv7_num.lowered_band P j x ltac:(clear - J K Len P;lia) X3 On) as (_ & LoY & _).
 assert (Y0:(0<=lowered P j x)%Z) by (unfold lin3e772_index.chargeAt in LoY;(clear - Bg J K LA LoY NA P x;lia)).
 destruct (lin3xv7_num.rung_token P j x n T ws q v Rg Ch M4 ltac:(clear - J K Len P;lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[(clear - J K N P Q; lia)|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - rewrite Forall_map. eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xv7_read.markFit. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg (P/2));(clear - H Hm J K Len P; lia)). lia.
 - unfold lin3xv7_read.markFit. rewrite (p4_scale P) in Tk. (clear - Bg Hf J K Len P Tk; lia).
 - exact (lin3xv7_num.lowered_stop P j x n T ws q v ltac:((clear - J K P; lia)) ltac:((clear - J K P; lia)) X3 On Fl Nl).
Qed.
(* what the contact leaves under the root row, over any rows X *)
Definition casB k (j:nat) (X:list run) : list run := let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in
 match a with Some g => cascadeBack P j (contact k) g (runsB P b X) | None => [] end.
(* The reading on any rung, any fee g whose rest holds the word of rung 0 with residue r *)
Theorem rung_read x0 mg k j g r y s : let P:=upperP k in let x:=contact k in x0<=1 -> 6<=k -> rootDate k mod 2=1 -> k+5+j<P -> j<=P/2 -> (x<=AP P)%Z -> onStrip P j x -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z ->
 (let '(_,(_,n,T,_)):=cascade P j x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r) ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros P x X01 K Odd J J2 Cap On R4 Gu Rm R0 R1 Y Lim Fr. pose proof (rung_facts k j K Odd J J2 Cap On) as Fa. fold P x in Fa.
 destruct (root_nums k K Odd) as (Rg & _ & M4 & _). fold P in Rg,M4. pose proof (proj1 Rg) as Big.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P j n T g r ltac:(lia) ltac:(lia) N R4 Gu (proj1 Cb) Rm) as Rs. rewrite <-Q in Rs.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=S j) by (rewrite length_map,length_app;cbn [length];(clear - J K Len P;lia)).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-j)) by (clear - Big J K N P Q;lia).
 exact (lin3xv7_read.read_drops x0 mg P m0 ms (2*P+2-j) _ _ r y s X01 ltac:((clear - Big P; lia)) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:((clear; lia)));(clear - H J2 P; lia)) ltac:(rewrite Lm;(clear - J P; lia)) Rs Y Lim Fr).
Qed.
Definition casR k (j:nat) (f:lin3f27_link.front) : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (casB k j) f.

(* The walk over any bottom B that the pass reads with growth gr, one visit or two; asks nothing of the contact but x <= AP *)
Theorem walk_bottom n0 z mm (B:list run->list run) f gr : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> (contact k<=AP P)%Z ->
 1<=gr<=4*P+13 ->
 (forall y s,Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
   exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (f,3) (y+gr) e /\ forall X,den (B X) 0inf=o (den X 0inf)) ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) B f).
Proof.
 intros k P Kz P64 BigC Odd Cap Gr Rd V. assert (K:6<=k) by (clear - Kz;lia).
 set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=low k). set (r:=seed k).
 pose proof (lin3w23_marker.last_marker k K P64) as Mq. fold q d r in Mq.
 change (mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q))) in V.
 pose proof (lin3x05_slot.mark_odd C Odd) as Mk.
 assert (Gd:S C<q /\ lin3v13_scan.guardsV d r (S C) (mk2 C) (mm-S C)).
 { rewrite <-Mk. destruct V as [->|(-> & Q2)].
   - destruct (lin3x05_guard.occ_layers k K Mq Odd Cap) as (L1 & L2). fold C q in L1. split;[exact L1|]. replace (S q-S C) with (S (q-S C)) by (clear - C L1 q;lia). exact L2.
   - destruct (lin3xf1_root.occ_plusA k K Odd Cap Q2) as (L1 & _ & L2 & _). exact (conj L1 L2). }
 destruct Gd as (Late & Gd).
 assert (Mm:S q<=mm<=S (S q)) by (destruct V as [->|(-> & _)];lia).
 assert (Mh:2*mk2 C<=S C) by (unfold lin3e259_index.markerAt;rewrite Nat.add_1_r;apply Nat.Div0.mul_div_le).
 unfold lin3xt2_prod.WalkG. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xt2_prod.gF]. fold k. fold C q d r P.
 split;[lia|]. split;[lia|]. exists (S (mm-S C)). split;[lia|]. split;[(clear - C Late V d q r;lia)|].
 intros fr y s Nf Lo Hi Fs. unfold lin3xt2_prod.walkB in *. cbn [lin3xt2_prod.gU] in *. fold k in Hi|-*. fold P C in Hi|-*.
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 remember (mm-S C) as t eqn:Et. destruct t as [|a];[exfalso;clear - Et Late Mm;lia|].
 set (sc:=lin3e716_iter.savedCount d r (S C) (mk2 C) (S a)) in *.
 change (dP d) with P in *.
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3e727_six.funding 9 fb P (y+sc) 3 s) by (unfold fb,lin3h97_link.frontS in *;destruct fr;[exact Fs|exact Fs|congruence]).
 assert (HP:P<=Pnx P) by (unfold Pnx;clear;lia).
 pose proof (lin3xe3_root.big_up k K) as BP. fold P in BP.
 destruct (lin3v13_scan.rewind_v d r (S C) (lin3i09_trail.root_row_ok k (S C) K ltac:(fold C;(clear - BigC C k;lia))) 9%Z (S C) (mk2 C) (S a) ltac:(clear;lia) (le_n _) Gd fb (y+sc) s ltac:(clear - BP C Et HP Lo P d k r sc;lia)
   ltac:(change (dP d) with P;fold sc;clear - Hi Mh;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with P in M1,Sz. fold sc in Sz.
 assert (Ar:lin3xu3_core.frontX 1 9 P y1 e1).
 { unfold lin3xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S C) (mk2 C))%bool;cbn [lin3v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (Rd y1 e1 ltac:(clear - Sz Lo;lia) ltac:(clear - Sz Hi Mh;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Mh;lia|]. split;[clear - Sz;lia|].
 intro X. rewrite D1,D2. reflexivity.
Qed.
(* C = 1 mod 4: no older word; the rest of the fee always holds the word *)
Theorem rung_read_one k j y s : let P:=upperP k in 6<=k -> rootDate k mod 4=1 -> k+5+j<P -> j<=P/2 -> (contact k<=AP P)%Z -> onStrip P j (contact k) ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (F1,3) (y+(2*P+7)) e /\ forall X,den (casB k j X) 0inf=o (den X 0inf).
Proof.
 intros P K M J J2 Cap On Y Lim Fr.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). fold P in Fl,Fu.
 destruct (root_nums k K Odd) as (Rg & Ch & M4 & _). fold P in Rg,Ch,M4.
 assert (Rm:let '(_,(_,n,T,_)):=cascade P j (contact k) in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) 3).
 { pose proof (rung_facts k j K Odd J J2 Cap On) as Fa. fold P in Fa. destruct (cascade P j (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
   exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4). }
 destruct (rung_read 1 9 k j g 3 y s ltac:(lia) K Odd J J2 Cap On ltac:(lia) Fu Rm ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - fold P in Mg. replace (y+(2*P+7)) with (y+2*P+6+1) by lia. exact Mg.
 - intro X. unfold casB. cbv zeta. rewrite S1. exact (D _).
Qed.
Theorem rung_walk n0 z mm j : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=1 -> k+5+j<P -> j<=P/2 -> (contact k<=AP P)%Z -> onStrip P j (contact k) ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (casR k j F1).
Proof.
 intros k P Kz P64 BigC M J J2 Cap On V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (walk_bottom n0 z mm (casB k j) F1 (2*P+7) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (rung_read_one k j y s ltac:(lia) M J J2 Cap On Y Lim Fr).
Qed.
End lin3xv7_root.

Module lin3xv7_three.
(* The ladder's root part at C = 3 mod 4. The tape is that of C = 1, but the row's older frozen word (size 2P + 3) stands behind, so the pass goes on
   through it and leaves on KV (front FV), growth 4P + 13.
   three_room: the rest of the fee holds the rung's word when the lowered charge A' (= A on rung 0, A - 8 X on rung 1) has 150 A' <= 3999 X. This is so
   on rung 0 up to 399.9 X and for every contact x <= AP on rung 1. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation bnE := lin3v07_zero.bnE.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due.
Lemma seek_top n T v : let '(u,Y,_):=lin3e775_clock.seek n T v in (u=n)%nat -> Y=T.
Proof.
 destruct n as [|n];cbn [lin3e775_clock.seek];[reflexivity|]. destruct (Z.ltb_spec T 0);[reflexivity|].
 pose proof (lin3xu2_seed.seek_le n (4*T-2*scale (S n)) (v+3*T)) as L. destruct (lin3e775_clock.seek n (4*T-2*scale (S n)) (v+3*T)) as [[u Y] w]. cbn [fst] in L. lia.
Qed.
(* the rest of the root's fee f at C = 3 holds the frozen word of rung 0 *)
Theorem three_room P b c y n T : lin3e42_fast.RegA P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> y mod 4=3 -> 0<=y ->
 352*scale P<15*lin3e772_index.chargeAt P y -> 150*lin3e772_index.chargeAt P y<=3999*scale P ->
 (n,T)=fst (lin3e775_law.priceSeek P y) -> lin3xu3_num.stopAt P n T ->
 lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung (lin3e271_full.train_cost P b c) (P+(P-n)) n T) 1.
Proof.
 intros RA Ch M4 Eb Ec Y3 Y0 Lo Hi Sk (S1 & S2 & S3 & S4). pose proof (proj1 RA) as R.
 destruct (lin3e724_tok.gold P b c RA M4 Eb Ec) as (Fe & F1). unfold lin3e229_hit.hitCost in Fe.
 pose proof (lin3e722_place.good_fee P b c RA M4 Eb Ec) as (Fu & _). change (Z.to_N _) with (lin3e271_full.train_cost P b c) in Fu.
 set (f:=lin3e271_full.train_cost P b c) in *.
 pose proof (lin3e38_sz.A_big P R) as Bg. pose proof (lin3e38_sz.n_A P R) as NA. pose proof (lin3e38_sz.L_A P R) as LA.
 pose proof (lin3e38_sz.KR_R P R) as KE. pose proof (lin3e38_sz.UK_R P R) as TE. pose proof (lin3e38_lvk.OG_R P R) as OG. pose proof (proj1 R) as P0.
 assert (TE':tollL P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact TE.
 pose proof (lin3xu3_num.need_form P R Ch) as Nd. change (4^Z.of_nat P) with (scale P) in *.
 assert (Sw:lin3e777_child.switchBand P y) by (unfold lin3e777_child.switchBand;lia).
 destruct (lin3e775_law.priceSeek P y) as [[u Y] w] eqn:E. cbn [fst] in Sk. injection Sk as <- <-.
 destruct (lin3xu3_num.back_marks P y n T w R Ch M4 Y3 Y0 Lo Sw E (conj S1 (conj S2 (conj S3 S4)))) as (_ & Cb & C4 & Cf).
 set (cost:=shortCost (P+(P-n)) n T) in *. set (bn:=Z.of_N (bnE (2*P+2))) in *. set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;(clear - Bg X;lia)).
 assert (Key:15*cost<=1533*(X*X)).
 { rewrite Cf. pose proof (scale_pos n) as N0. destruct (Nat.eq_dec n P) as [En|En].
   - pose proof (seek_top P (lin3e775_seed.lowStart P y) (KR P-3*y+6)) as Tp. unfold lin3e775_law.priceSeek in E. rewrite E in Tp. specialize (Tp En). subst n. fold X. unfold lin3e775_seed.lowStart in Tp. fold X in Tp.
     assert (B:X*(100*(-T))<=X*(266*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - Bg Hi LA Tp X;lia)). replace (X*(100*(-T))) with (100*(X*(-T))) in B by ring. replace (X*(266*X)) with (266*(X*X)) in B by ring. clear - B Bg C4 Cf LA NA Nd Tp X XX bn cost;lia.
   - assert (S5:4*scale n<=X) by (unfold X;rewrite <-scaleS;unfold scale;apply Z.pow_le_mono_r;lia). set (s:=scale n) in *.
     assert (B:s*(-T)<=s*(8*s)) by (apply Z.mul_le_mono_nonneg_l;(clear - N0 S4 s;lia)). replace (s*(8*s)) with (8*(s*s)) in B by ring.
     assert (B2:(4*s)*(4*s)<=X*X) by (apply Z.mul_le_mono_nonneg;(clear - En N0 S1 S3 S5 X s;lia)). replace ((4*s)*(4*s)) with (16*(s*s)) in B2 by ring. clear - B B2 Bg C4 Cf En Hi Lo NA Nd S1 X XX bn cost s;lia. }
 assert (B0:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;[lia|exact (proj1 Eb)]). pose proof (proj1 Ec) as C0.
 pose proof (N2Z.is_nonneg (bnE (2*P+2))) as Bp. fold bn in Bp.
 assert (Fit:X<=Z.of_N f-4-cost-bn) by (clear - B0 Bg C0 C4 Cf F1 Fe KE Key LA Nd OG P0 S1 S2 TE' X XX bn cost f;lia).
 assert (Rv:Z.of_N (lin3xv7_num.restRung f (P+(P-n)) n T)=Z.of_N f-4-cost) by (unfold lin3xv7_num.restRung;fold cost;apply Z2N.id;lia).
 assert (Le:(bnE (2*P+2)<=lin3xv7_num.restRung f (P+(P-n)) n T)%N) by (apply N2Z.inj_le;rewrite Rv;fold bn;(clear - B0 Bg C0 C4 Cf F1 Fe Fit KE Key LA Nd OG P0 S1 S2 TE' X bn cost f;lia)).
 split;[exact Le|]. split.
 - apply (lin3xu3_num.rN_of _ 1%nat ltac:(lia)). rewrite (N2Z.inj_sub _ _ Le),Rv. fold bn. change (Z.of_nat 1) with 1.
   assert (Md:exists z,Z.of_nat P=4*z). { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z Ez]. exists (Z.of_nat z). clear - Ez;lia. }
   destruct Md as [z Md]. clear - F1 C4 Nd Md. lia.
 - rewrite (N2Z.inj_sub _ _ Le),Rv. fold bn. rewrite lin3xv7_root.p4_scale. fold X. clear - B0 Bg C0 C4 Cb Cf F1 Fe Fit Fu KE LA Nd OG TE' X XX bn cost f;lia.
Qed.
(* the price band of a rung for a contact in the slot marker *)
Lemma rung_low P j x : lin3e38_sz.RegSz P -> (j<P)%nat -> x mod 4=3 -> x<=AP P -> onStrip P j x -> (1<=j)%nat -> 150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P.
Proof.
 intros R J X3 Cap On J1. destruct (lin3xv7_num.lowered_band P j x J X3 On) as (_ & _ & _ & E). set (y:=lowered P j x) in *.
 pose proof (lin3e38_sz.AP_R P R) as AE. pose proof (lin3e38_sz.L_A P R) as LA. change (4^Z.of_nat P) with (scale P) in LA. pose proof (scale_pos P) as X0.
 pose proof (lin3xu9_mark.scale_mono (S P-j) P ltac:(lia)) as M. rewrite scaleS in E. unfold lin3e772_index.chargeAt. lia.
Qed.
(* the reading: the rung's word, then the older word, exit on KV *)
Local Open Scope nat_scope.
Theorem rung_read_three k j y s : let P:=upperP k in 6<=k -> rootDate k mod 4=3 -> k+5+j<P -> j<=P/2 -> (contact k<=AP P)%Z -> onStrip P j (contact k) ->
 (150*lin3e772_index.chargeAt P (lowered P j (contact k))<=3999*scale P)%Z ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (FV,3) (y+(4*P+13)) e /\ forall X,den (lin3xv7_root.casB k j X) 0inf=o (den X 0inf).
Proof.
 intros P K M J J2 Cap On W Y Lim Fr.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *. fold P in L,Pb,Rb,S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3xv7_root.rung_facts k j K Odd J J2 Cap On) as Fa. fold P in Fa.
 destruct (lin3xv7_num.lowered_band P j (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Rm:let '(_,(_,n,T,_)):=cascade P j (contact k) in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) 1).
 { destruct (cascade P j (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St).
   exact (three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;(clear - Bg LoY NA P Y3;lia)) LoY W Sk St). }
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z) .
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 destruct (lin3xv7_root.rung_read 1 9 k j g 1 y s ltac:(clear;lia) K Odd J J2 Cap On ltac:(clear;lia) Fu Rm ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 fold P in M1. pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3xu3_core.lone_word (9+1) P 0 (y+2*P+6+1) e1 gf ltac:(clear;lia) ltac:(clear;lia) L M4 Ch ltac:(clear - L P Y;lia) ltac:(clear - L Lim P;lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
 - replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. fold P. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem rung_walk_three n0 z mm j : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> k+5+j<P -> j<=P/2 -> (contact k<=AP P)%Z -> onStrip P j (contact k) ->
 (150*lin3e772_index.chargeAt P (lowered P j (contact k))<=3999*scale P)%Z ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (lin3xv7_root.casR k j FV).
Proof.
 intros k P Kz P64 BigC M J J2 Cap On W V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (lin3xv7_root.walk_bottom n0 z mm (lin3xv7_root.casB k j) FV (4*P+13) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (rung_read_three k j y s ltac:(lia) M J J2 Cap On W Y Lim Fr).
Qed.
End lin3xv7_three.

Module lin3xw3_fall.
(* A register that fell j times, read by the next one.  One statement for every price: the visit has left the labels ls, v and the child (q,n,T) (lin3xu2_core.fallsTo); nothing is asked of the way they were made.
   fallen    : the premises: sizes, the strip j of the price x, the labels at least 4^f + 2, f any floor index (lin3xx3_fit.floorOK)
   fall_facts: the marks fit, the token is 0 mod 4, the bill is at most 274 X^2 and 0 mod 4;   fall_two, fall_zero: the rest of the fee holds the word (date 2 mod 4, date 0 mod 4)
   fall_read : the reading at either head digit;   fall_slot : the whole slot with its older word *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation limit := lin3e714_train.limit.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Definition roomT P (n:nat) (T:Z) (g:N) (r:nat) : Prop := lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
Definition feeRoom P (n:nat) (T:Z) (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => roomT P n T g 3
 | Some gf => roomT P n T g 1 /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3%nat end.
Definition frontD (b:option N) : lin3f27_link.front := match b with None => lin3f27_link.F1 | Some _ => lin3f27_link.FV end.
Definition growD (P:nat) (b:option N) : nat := match b with None => (2*P+7)%nat | Some _ => (4*P+13)%nat end.
Definition fallen P f j x ls q n T v : Prop :=
 (RegSz P /\ ChSz P /\ (P mod 4=0)%nat /\ x mod 4=3) /\ ((j<P)%nat /\ (j+f<=P)%nat /\ lin3xx3_fit.floorOK P f) /\ onStrip P j x /\
 fallsTo P j x ls q n T v /\ (P<=2*n+3)%nat /\ Forall (fun m=>p4 f+2<=m<=64*p4 (Pnx P)) (List.app ls [v]).
Lemma lowered_pos P j x : RegSz P -> (j<P)%nat -> x mod 4=3 -> onStrip P j x -> 0<=lowered P j x.
Proof.
 intros Rg J X3 On. destruct (lin3xv7_num.lowered_band P j x J X3 On) as (_ & LoY & _). pose proof (scale_pos P) as X0.
 pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P) with (scale P) in NA,Bg. unfold lin3e772_index.chargeAt in LoY. lia.
Qed.
(* the label of the last register is above the floor *)
Lemma floor_label P f j : (j+f<=P)%nat -> p4 f+2<=6*Z.of_N (LpN (P-j))+2.
Proof.
 intro J. pose proof (lin3e35_hcr.pow4_L (P-j)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
 pose proof (lin3x11_debris.p4_mono f (P-j) ltac:(lia)) as M2. pose proof (lin3f27_link.p4_nonneg (P-j)). pose proof (lin3e35_kap.LpN_lin (P-j)). lia.
Qed.
Section Fall.
Variables (P f j:nat) (x:Z) (ls:list Z) (q n:nat) (T v:Z).
Hypothesis H : fallen P f j x ls q n T v.
Local Notation marks := (List.map (fun m=>Z.to_N (m-2)) (List.app ls [v])).
Local Notation back g R := (trailRuns (dropped (List.app ls [v]) (shortToken q n T)) (shortTape g R q n T)).
Theorem fall_facts :
 length ls=j /\ (1<=n<=P)%nat /\ q=(P-j+(P-n))%nat /\ Forall (lin3xx3_fit.fitF P f) marks /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0%nat /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0 /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P j x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 destruct H as ((Rg & Ch & M4 & X3) & (J & J2 & Fo) & On & Fl & Nl & All). pose proof Fl as (Len & _ & _ & N & Q & _ & Sk).
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 destruct (lin3xv7_num.rung_token P j x n T ls q v Rg Ch M4 J (lowered_pos P j x Rg J X3 On) X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[lia|]. split;[|split;[unfold lin3xx3_fit.fitF;lia|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact Sk|exact (lin3xv7_num.lowered_stop P j x n T ls q v ltac:(lia) J X3 On Fl Nl)]]]]]].
 rewrite Forall_map. eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xx3_fit.fitF. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg f);lia). lia.
Qed.
Theorem fall_two g : 446*(scale P*scale P)<=Z.of_N g -> Z.of_N g<=64*p4 (Pnx P) -> rN g=3%nat -> roomT P n T g 3.
Proof.
 intros Fl Fu Fr. destruct fall_facts as (_ & _ & _ & _ & _ & _ & Cb & C4 & _). destruct H as ((Rg & Ch & M4 & _) & _).
 exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr Cb C4).
Qed.
Theorem fall_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> 150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P -> roomT P n T (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec Xl. destruct fall_facts as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St). destruct H as ((Rg & Ch & M4 & X3) & (J & _) & On & _).
 destruct (lin3xv7_num.lowered_band P j x J X3 On) as (Y3 & LoY & _).
 exact (lin3xv7_three.three_room P b c _ n T RA Ch M4 Eb Ec Y3 (lowered_pos P j x Rg J X3 On) LoY Xl Sk St).
Qed.
Local Open Scope nat_scope.
Theorem fall_read x0 mg g r y s : x0<=1 -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> roomT P n T g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (back g R) 0inf=o (den R 0inf).
Proof.
 intros X01 R4 Gu Rm R0 R1 Y Lim Fr. destruct fall_facts as (Len & N & Q & All & Tk & T0 & Cb & _). destruct H as ((Rg & _) & (J & J2 & Fo) & _). pose proof (proj1 Rg) as Big.
 pose proof (lin3xv7_num.rung_rest P j n T g r ltac:(lia) J N R4 Gu (proj1 Cb) Rm) as Rs. rewrite <-Q in Rs.
 unfold dropped,shortTape. assert (Lm:length marks=S j) by (rewrite length_map,length_app;cbn [length];lia).
 destruct marks as [|m0 ms] eqn:Em;[discriminate|]. replace (q+n+3) with (S (2*P+2-j)) by (clear - Big J N Q;lia).
 exact (lin3xx3_fit.read_drops x0 mg P f m0 ms (2*P+2-j) _ _ r y s X01 Fo R0 R1 All Tk T0 ltac:(lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
Theorem fall_slot mg g b y s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> feeRoom P n T g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG (mg+1) (Pnx P) (frontD b,3) (y+growD P b) e /\ forall R,den (back g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Gu & Rd) Y Lim Fr. pose proof H as ((Rg & Ch & M4 & _) & _). pose proof (proj1 Rg) as Big. destruct b as [gf|].
 - destruct Rd as (Rm & Pb & Rb). destruct (fall_read 1 mg g 1 y s ltac:(lia) ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm. assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R1;lia).
   destruct (lin3xu3_core.lone_word (mg+1) P 0 (y+2*P+6+1) e1 gf ltac:(clear;lia) R ltac:(clear - Big;lia) M4 Ch ltac:(clear - Big Y;lia) ltac:(clear - Big Lim;lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
   + unfold growD,frontD. replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct (fall_read 1 mg g 3 y s ltac:(clear;lia) ltac:(clear;lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. unfold growD,frontD. replace (y+(2*P+7)) with (y+2*P+6+1) by lia. exact M1.
Qed.
End Fall.
End lin3xw3_fall.

Module lin3xw4_num.
(* The numbers of the deep tape on strip S i, i a variable.
   
   deep_facts   : i + 2 markers in range, the token 0 mod 4, the bill at most 274 X^2 and 0 mod 4; the short word has size 2 P + 1 - i
   room_two     : the rest of a fee 3 mod 4 (date 2 mod 4) holds the word
   room_zero    : the rest of a fee 1 mod 4 (date 0 mod 4) holds the word on every strip S i: the lowered charge is at most 25.47 X, the word needs at most 26.66 X. *)
(* the price of a strip, in X *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Lemma strip_price P i x : (S (S i)<=S P)%nat -> onStrip P (S i) x -> 352*scale P<15*chargeAt P x<512*scale P /\ 15*chargeAt P (lowered P (S i) x)<=382*scale P.
Proof.
 intros J (Lo & Hi). pose proof (raise_closed (S i) P ltac:(lia)) as R1. pose proof (raise_closed (S (S i)) P ltac:(lia)) as R2. pose proof (scale_pos P) as X0.
 pose proof (lowered_seed P (S i) x) as E. rewrite (raise_last (S i) P ltac:(lia)),Z.add_assoc,<-E in Hi. rewrite <-E in Lo.
 pose proof (lin3xu9_mark.scale_mono (P-S i) (P-1) ltac:(lia)) as M. assert (E1:scale P=4*scale (P-1)) by (rewrite <-scaleS;f_equal;lia).
 replace (S P-S i)%nat with (S (P-S i)) in R1 by lia. rewrite !scaleS in *. pose proof (scale_pos (P-S i)) as Y0. pose proof (scale_pos (S P-S (S i))) as Z0'.
 replace (S P-S (S i))%nat with (P-S i)%nat in R2 by lia. unfold lin3e775_seed.lowStart in *. lia.
Qed.
Lemma half_floor P : RegSz P -> lin3xx3_fit.floorOK P (P/2).
Proof.
 intro R. pose proof (proj1 R) as Big. pose proof (lin3xw8b_num.F_half P ltac:(lia)) as F. pose proof (Nat.div_mod P 2 ltac:(lia)). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)).
 assert (0<=lin3xw8b_num.thinF P) by (unfold lin3xw8b_num.thinF;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]). unfold lin3xx3_fit.floorOK. lia.
Qed.
(* past AP the visit leaves a fallen register, any floor f *)
Theorem high_fallen P f h i x : RegSz P -> ChSz P -> (P mod 4=0)%nat -> x mod 4=3 -> (2<=h)%nat -> (h+S i<P)%nat -> (S i+f<=P)%nat -> lin3xx3_fit.floorOK P f ->
 windowed P h x -> (exists a b G,highSlot P x a b G) -> onStrip P (S i) x -> let '(ws,(q,n,T,v)):=cascadeH P i x in lin3xw3_fall.fallen P f (S i) x (sixLabel P::ws) q n T v.
Proof.
 intros Rg Ch M4 X3 H2 J J2 Fo W (a & b & G & Sl') On.
 pose proof (proj1 Rg) as Big0. destruct (strip_price P i x ltac:(lia) On) as ((X1 & X2) & Xl).
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P))) by apply lin3xu3_num.pnx_big.
 assert (Sq:1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P)) by (split;nia).
 pose proof (lin3xw3_fall.floor_label P f (S i) J2) as Pw.
 unfold lin3e772_index.chargeAt in X1,X2.
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P h x a b G i (p4 f+2) (64*p4 (Pnx P)) H2 J (lin3xu9_cast.fam_windowed P h x W) Sl' On Pw ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All)).
 split;[exact (conj Rg (conj Ch (conj M4 X3)))|]. split;[split;[lia|exact (conj J2 Fo)]|]. split;[exact On|]. split;[exact Fl|]. split;[exact Nl|].
 cbn [app]. constructor;[|exact All]. unfold sixLabel. lia.
Qed.
Section Deep.
Variables (P h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : x mod 4=3.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
Lemma deep_fallen : let '(ws,(q,n,T,v)):=cascadeH P i x in lin3xw3_fall.fallen P (P/2) (S i) x (sixLabel P::ws) q n T v.
Proof. apply (high_fallen P (P/2) h i x Rg Ch M4 X3 H2 J);[pose proof (Nat.div_mod P 2 ltac:(lia));lia|exact (half_floor P Rg)|exact W|exact Sl|exact On]. Qed.
Definition roomFor (g:N) (r:nat) : Prop := let '(_,(_,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
End Deep.
End lin3xw4_num.

Module lin3xw4_read.
(* The next pass reads the deep tape of a row on strip S i, i a variable. For every route (lin3xv7_read.read_drops).
   deep_read  : i + 2 markers, token, the word of size 2 P + 1 - i, the rest: exit K1 with the other head digit, growth 2 P + 6 + x0, for every i
   read_slot  : the whole slot in the main register (head digit 1): exit F1, growth 2 P + 7 without an older word (date 2 mod 4); exit FV, growth 4 P + 13 through the older word (date 0 mod 4) *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Section Deep.
Variables (P h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
(* the slot: its fee and the older word behind it *)
Definition deepRead (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => lin3xw4_num.roomFor P i x g 3
 | Some gf => lin3xw4_num.roomFor P i x g 1 /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Definition frontD (b:option N) : lin3f27_link.front := match b with None => F1 | Some _ => FV end.
Definition growD (b:option N) : nat := match b with None => 2*P+7 | Some _ => 4*P+13 end.
Theorem read_slot mg g b y s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> deepRead g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG (mg+1) (Pnx P) (frontD b,3) (y+growD b) e /\
  forall R,den (highBack P i x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 Rd Y Lim Fr. pose proof (lin3xw4_num.deep_fallen P h i x Rg Ch M4 X3 H2 J J2 W Sl On) as F. unfold highBack. unfold deepRead,lin3xw4_num.roomFor in Rd.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_slot _ _ _ _ _ _ _ _ _ F mg g b y s R0 R1 Rd Y Lim Fr).
Qed.
End Deep.
End lin3xw4_read.

Module lin3xx7_strip.
(* An even date whose price is at most AP and above the merge law (15 A > 352 X), any row.
   What the machine does: the contact lands inside the slot marker, the short child does not fit at once, and the visit leaves n+1 markers, a token and the short word of size 2P+3-n (lin3xu2_row.cascadeBack P n), n the strip.
   deep_visit : from the date to the last date, any clock;  low_facts, room_two, room_zero : the numbers;  read_slot : the next register;  lowDate, low_walk_row : the row as a walkB, front F1 (date 2 mod 4) or FV (0 mod 4). *)
Import List lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix
 lin3e659_bound lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e666_tail lin3e674_clock lin3r_rules
 lin3b2_rle lin3e20_zone lin3e34_tr lin3e732_parent lin3e227_upper lin3e551_read lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge
 lin3e257_budget lin3e647_price lin3e729_slots lin3e729_row lin3e729_caller lin3e716_iter lin3e558_quiet lin3e594_pass lin3e664_solid lin3e766_place
 lin3e766_growth lin3e766_turn lin3e766_roll.
Local Open Scope nat_scope.
Local Notation enoughSlot := lin3e776_enough.enoughSlot.
Local Notation deepSlot := lin3xw4_visit.deepSlot.
Local Notation deepRow := lin3xw4_visit.deepRow.
Local Notation slotEnough := lin3xw4_visit.slotEnough.
Local Opaque rowPrice.
Local Transparent valueAt.
Section Scan.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Long : durable d r u.
Hypothesis Old : intact d r u h.
Hypothesis U1 : 1<=u.
Hypothesis Hw : dh d<=P-1.
Hypothesis Cap : (x<=AP P)%Z.
Lemma under : (AP P<tollL P)%Z.
Proof. clear -V. pose proof (proj1 (proj2 V)) as Rg. pose proof (lin3h78_wide.ap_form _ Rg). pose proof (lin3h78_wide.toll_form _ Rg). pose proof (lin3w11_rows.size_pow _ (proj1 Rg)). lia. Qed.
Theorem row_scan : let rs:=saved d r u h in let a:=rowIn d r u in
 lin3xd0_row.shortScan d a rs /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h.
Proof.
 intros rs a. pose proof Hw as Hw0. destruct (lin3xw4_visit.any_scan d r u V Rap (Z.le_lt_trans _ _ _ Cap under) Long Old U1) as (Gap & B & Pd & Ne & LP & RL). fold rs a in B,Ne,LP,RL.
 split;[|exact (conj LP RL)]. pose proof V as (D & Rg & _). pose proof (Nat.Div0.mul_div_le u 2) as Hu. pose proof D as (_ & _ & _ & LO & _).
 assert (Hh:(dlo d<=x<=AP P)%Z) by (split;[exact (lin3e669_align.floor_value d r u h V ltac:(lia))|exact Cap]).
 split;[exact D|]. split;[exact Rg|]. split;[exact Gap|]. split;[split;[exact B|]|fold P a rs;rewrite LP;lia].
 fold P a rs. rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split;[rewrite RL;exact Pd|].
 constructor;[|constructor]. change (last (lin3e34_tr.newL P a rs) 0%Z) with (lin3e525_tick.lastPaid P a rs). rewrite LP. split;[exact Hh|exact (Long u h (le_n _) ltac:(lia) Hh)].
Qed.
(* the shape is a walk of the row at this date *)
Definition deepWalk (back:nat->Z->N->list run->list run) : Prop := forall g R,enoughSlot P g ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,None)] R [(passGaps d r (S u) h,None,None)] (back P x g R).
Hypothesis H2 : (2<=dh d).
Theorem low_walk i : dh d+i<P -> lin3xu2_seed.windowed P (dh d) x -> lin3xu2_core.onStrip P i x -> deepWalk (fun P=>lin3xu2_row.cascadeBack P i).
Proof.
 intros J W On g R Fee. destruct row_scan as (S0 & LP & RL). pose proof (lin3xu2_row.cascade_row d (rowIn d r u) (saved d r u h) g R i S0 H2 J) as G. cbv zeta in G. rewrite LP,RL in G. exact (G W On Fee).
Qed.
End Scan.
Theorem deep_turn d r u (V:viable d r) (Rap:rapid d) (U1:1<=u) (Hw:dh d<=dP d-1) (Cap:(valueAt d r u (u/2)<=AP (dP d))%Z) : forall back j g b T,deepWalk d r u back -> enoughSlot (dP d) g ->
 exists w Y,walks (dP d) (rowIn d r u) [(passGaps d r u (u/2)++[sixGap (dP d)],Some g,b)] T w Y /\ kept d r (S u) (u/2) Y w (deepSlot back d (valueAt d r u (u/2)) (j,sixGap (dP d),Some g,b) T).
Proof. exact (lin3xw4_visit.any_turn d r u V Rap (Z.le_lt_trans _ _ _ Cap (under d r V))). Qed.
Theorem deep_visit back A d r i u m R z c :
 let P:=dP d in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A -> u<m -> readyRow d r i u m ->
 (dM d<x)%Z -> dh d<=P-1 -> (x<=AP P)%Z -> u mod 2=0 -> 9<=u -> deepWalk d r u back -> slotEnough P (returnFields d r u) ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (deepRow back d r u m R) m [] dst.
Proof.
 intros P x Flex Walk U Ready Lo Hw Ld. exact (lin3xw4_visit.any_visit back A d r i u m R z c Flex Walk U Ready Lo (Z.le_lt_trans _ _ _ Ld (under d r (proj1 (Ready U))))).
Qed.
End lin3xx7_strip.

Module lin3xx7_read.
(* The numbers and the reading of the tape cascadeBack P j at any row price at most AP; see lin3xx7_strip.
   low_facts, room_two (fee 3 mod 4), room_zero (fee 1 mod 4, lowered charge at most 26.66 X), low_read, read_slot. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Section Low.
Variables (P h j:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+j<P)%nat.
Hypothesis J2 : (j<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Cap : (x<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P x e a b.
Hypothesis On : onStrip P j x.
(* up to AP the visit leaves a fallen register *)
Lemma low_fallen : let '(ws,(q,n,T,v)):=cascade P j x in lin3xw3_fall.fallen P (P/2) j x ws q n T v.
Proof.
 destruct Sl as (e & a & b & Sl0). pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (lin3xw4_num.half_floor P Rg) as Fo.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 pose proof (lin3xw3_fall.floor_label P (P/2) j ltac:(lia)) as Lo.
 pose proof (lin3xu9_visit.slot_visit _ lin3xu9_res.res_good P h x a b e j (p4 (P/2)+2)%Z (64*p4 (Pnx P))%Z Rg ltac:(lia) J (lin3xu9_cast.fam_windowed P h x W) Sl0 On Lo ltac:(lia) ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All) & _).
 split;[exact (conj Rg (conj Ch (conj M4 X3)))|]. split;[split;[lia|split;[lia|exact Fo]]|]. exact (conj On (conj Fl (conj Nl All))).
Qed.
Theorem low_facts :
 let '(ws,(q,n,T,v)):=cascade P j x in
 length ws=j /\ 1<=n<=P /\ q=P-j+(P-n) /\ Forall (lin3xv7_read.markFit P) (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) /\
 lin3xv7_read.markFit P (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P j x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 pose proof low_fallen as F. destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_facts _ _ _ _ _ _ _ _ _ F).
Qed.
Definition roomFor (g:N) (r:nat) : Prop := let '(_,(_,n,T,_)):=cascade P j x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
Theorem room_two g : (446*(scale P*scale P)<=Z.of_N g)%Z -> (Z.of_N g<=64*p4 (Pnx P))%Z -> rN g=3 -> roomFor g 3.
Proof.
 intros Fl Fu Fr. unfold roomFor. pose proof low_fallen as F. destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_two _ _ _ _ _ _ _ _ _ F g Fl Fu Fr).
Qed.
Theorem room_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> (150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P)%Z -> roomFor (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec Xl. unfold roomFor. pose proof low_fallen as F. destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_zero _ _ _ _ _ _ _ _ _ F b c RA Eb Ec Xl).
Qed.
Theorem low_read x0 mg g r y s : x0<=1 -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> roomFor g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros X01 R4 Gu Rm R0 R1 Y Lim Fr. pose proof low_fallen as F. unfold cascadeBack. unfold roomFor in Rm.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_read _ _ _ _ _ _ _ _ _ F x0 mg g r y s X01 R4 Gu Rm R0 R1 Y Lim Fr).
Qed.
(* the slot: its fee and the older word behind it *)
Definition lowRead (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => roomFor g 3
 | Some gf => roomFor g 1 /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
(* The front and the growth of lin3xw4_read. *)
Local Notation frontD := lin3xw4_read.frontD.
Local Notation growD := (lin3xw4_read.growD P).
Theorem read_slot mg g b y s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lowRead g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG (mg+1) (Pnx P) (frontD b,3) (y+growD b) e /\
  forall R,den (cascadeBack P j x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 Rd Y Lim Fr. pose proof low_fallen as F. unfold cascadeBack. unfold lowRead,roomFor in Rd.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_slot _ _ _ _ _ _ _ _ _ F mg g b y s R0 R1 Rd Y Lim Fr).
Qed.
End Low.
End lin3xx7_read.

Module lin3xz3_deep.
(* The numbers and the reading of the strip tape S i at either head digit x0,
   for every i with S i + f <= P, f any floor index (lin3xx3_fit.floorOK). *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Section Deep.
Variables (P f h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : x mod 4=3.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i+f<=P)%nat.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
Theorem deep_facts :
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length ws=i /\ (1<=n<=P)%nat /\ q=(P-S i+(P-n))%nat /\ Forall (lin3xx3_fit.fitF P f) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0%nat /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0 /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 pose proof (lin3xw4_num.high_fallen P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as F. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct (lin3xw3_fall.fall_facts _ _ _ _ _ _ _ _ _ F) as (Len & R). split;[exact (Nat.succ_inj _ _ Len)|exact R].
Qed.
Theorem room_two g : 446*(scale P*scale P)<=Z.of_N g -> Z.of_N g<=64*p4 (Pnx P) -> rN g=3%nat -> lin3xw4_num.roomFor P i x g 3.
Proof.
 intros Fl Fu Fr. unfold lin3xw4_num.roomFor. pose proof (lin3xw4_num.high_fallen P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as F. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_two _ _ _ _ _ _ _ _ _ F g Fl Fu Fr).
Qed.
Theorem room_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> lin3xw4_num.roomFor P i x (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec. unfold lin3xw4_num.roomFor. pose proof (lin3xw4_num.high_fallen P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as F. destruct (lin3xw4_num.strip_price P i x ltac:(lia) On) as (_ & Xl). pose proof (scale_pos P) as X0.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_zero _ _ _ _ _ _ _ _ _ F b c RA Eb Ec ltac:(lia)).
Qed.
Local Open Scope nat_scope.
Theorem deep_read x0 mg g r y s : x0<=1 -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xw4_num.roomFor P i x g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros X01 R4 Gu Rm R0 R1 Y Lim Fr. pose proof (lin3xw4_num.high_fallen P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as F. unfold highBack. unfold lin3xw4_num.roomFor in Rm.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_read _ _ _ _ _ _ _ _ _ F x0 mg g r y s X01 R4 Gu Rm R0 R1 Y Lim Fr).
Qed.
End Deep.
End lin3xz3_deep.
