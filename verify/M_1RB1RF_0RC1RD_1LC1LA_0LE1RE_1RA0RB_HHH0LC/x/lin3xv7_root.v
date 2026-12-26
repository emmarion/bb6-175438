(* lin3xv7_root (lin3xv7, 2026-12-25): THE LADDER AT THE ROOT AS A ROOT PART, the rung j a variable.
   The visit is lin3xu2_root.root_cascade (proved before; not proved again here).  New: the numbers of its tape at the root (rung_facts), its reading by the next pass at any rung (rung_read),
   and the root part casR j in the form of lin3xt2_prod: RootLawG (rung_law, any odd date) and WalkG (rung_walk, C = 1 mod 4, one visit and two visits, contact at most AP). *)
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3e504_hist.due.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
(* the root's numbers without a price band *)
Lemma root_nums k : 7<=k -> rootDate k mod 2=1 -> let P:=upperP k in
 lin3e38_sz.RegSz P /\ lin3e39_sz.ChSz P /\ P mod 4=0 /\ (contact k mod 4=3 /\ 0<=contact k)%Z.
Proof.
 intros K Odd P. pose proof (root_date k K) as F. pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with P in Rg.
 destruct (lin3e669_origin.bottom_ready k K) as [V _].
 pose proof (lin3e669_align.floor_value _ _ (rootDate k) (markerAt 2 (rootDate k)) V ltac:(unfold markerAt;pose proof (Nat.Div0.mul_div_le (rootDate k+1) 2);lia)) as A0.
 change (lin3e38_fin.lo2K k<=contact k)%Z in A0. unfold lin3e38_fin.lo2K in A0.
 split;[exact Rg|]. split;[exact (lin3e39_sz.chPL k 1 ltac:(lia))|]. split.
 { apply Nat.Lcm0.mod_divide. exists (lin3e35_kap.PK k+2). unfold P,upperP,Pnx. lia. }
 split;[|lia].
 pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res. change (contact k mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k)%Z in Res.
 pose proof (lin3e38_win.c2K_m4 k ltac:(lia)) as M3. rewrite <-Res in M3.
 pose proof (Z.div_mod (contact k) (lin3e9_inv.mZ (k+5)) ltac:(unfold lin3e9_inv.mZ;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (k+5))) ltac:(lia) ltac:(lia));lia)) as D.
 assert (E:exists e,lin3e9_inv.mZ (k+5)=(4*e)%Z) by (exists (4^Z.of_nat (k+5))%Z;unfold lin3e9_inv.mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 destruct E as (e & E). rewrite E in D,M3. revert D M3. generalize (contact k mod (4*e))%Z (contact k/(4*e))%Z. clear. intros. lia.
Qed.
Local Opaque upperP.
Lemma root_slot k : 7<=k -> rootDate k mod 2=1 -> (contact k<=AP (upperP k))%Z -> exists e a b,lin3xt9_core.ddSlot (upperP k) (contact k) e a b.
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
(* THE TAPE'S NUMBERS ON RUNG j *)
Theorem rung_facts k j : let P:=upperP k in let x:=contact k in 7<=k -> rootDate k mod 2=1 -> k+5+j<P -> j<=P/2 -> (x<=AP P)%Z -> onStrip P j x ->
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
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 assert (Lo:(p4 (P/2)+2<=6*Z.of_N (LpN (P-j))+2)%Z).
 { pose proof (lin3e35_hcr.pow4_L (P-j)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono (P/2) (P-j) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-j)). pose proof (lin3e35_kap.LpN_lin (P-j)). lia. }
 pose proof (lin3xu9_visit.slot_visit _ lin3xu9_res.res_good P (k+5) x a b e j (p4 (P/2)+2)%Z (64*p4 (Pnx P))%Z Rg ltac:(lia) J (lin3xu9_cast.fam_windowed P (k+5) x W) Sl On Lo
   ltac:(lia) ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All) & _). pose proof Fl as (Len & _ & _ & N & Q & _).
 destruct (lin3xv7_num.lowered_band P j x ltac:(lia) X3 On) as (_ & LoY & _).
 assert (Y0:(0<=lowered P j x)%Z) by (unfold lin3e772_index.chargeAt in LoY;lia).
 destruct (lin3xv7_num.rung_token P j x n T ws q v Rg Ch M4 ltac:(lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[lia|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - rewrite Forall_map. eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xv7_read.markFit. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg (P/2));lia). lia.
 - unfold lin3xv7_read.markFit. rewrite (p4_scale P) in Tk. lia.
 - exact (lin3xv7_num.lowered_stop P j x n T ws q v ltac:(lia) ltac:(lia) X3 On Fl Nl).
Qed.
(* what the contact leaves under the root row, over any rows X *)
Definition casB k (j:nat) (X:list run) : list run := let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in
 match a with Some g => cascadeBack P j (contact k) g (runsB P b X) | None => [] end.
Lemma cas_is k j U : lin3xu2_root.bottomOf (fun P=>cascadeBack P j) k U=casB k j (lin3e786_switch.secondOut k (rootDate k) U).
Proof. unfold lin3xu2_root.bottomOf,casB. cbv zeta. destruct (slots k (rootDate k)) as [[[m G] a] b]. reflexivity. Qed.
(* THE READING ON ANY RUNG, any fee g whose rest holds the word of rung 0 with residue r *)
Theorem rung_read x0 mg k j g r y s : let P:=upperP k in let x:=contact k in x0<=1 -> 7<=k -> rootDate k mod 2=1 -> k+5+j<P -> j<=P/2 -> (x<=AP P)%Z -> onStrip P j x -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z ->
 (let '(_,(_,n,T,_)):=cascade P j x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r) ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros P x X01 K Odd J J2 Cap On R4 Gu Rm R0 R1 Y Lim Fr. pose proof (rung_facts k j K Odd J J2 Cap On) as Fa. fold P x in Fa.
 destruct (root_nums k K Odd) as (Rg & _ & M4 & _). fold P in Rg,M4. pose proof (proj1 Rg) as Big.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P j n T g r ltac:(lia) ltac:(lia) N R4 Gu (proj1 Cb) Rm) as Rs. rewrite <-Q in Rs.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=S j) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-j)) by lia.
 exact (lin3xv7_read.read_drops x0 mg P m0 ms (2*P+2-j) _ _ r y s X01 ltac:(lia) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
Definition casR k (j:nat) (f:lin3f27_link.front) : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (casB k j) f.
(* THE VISIT, any odd date *)
Theorem rung_law n0 j f : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 -> k+5+j<upperP k -> (contact k<=AP (upperP k))%Z -> onStrip (upperP k) j (contact k) ->
 lin3ya8_z_xt2_prod.RootLawG n0 (rootDate k) (casR k j f).
Proof.
 intros k K Odd J Cap On U c At. destruct (lin3xu2_root.root_cascade (S n0) U c j K Odd J Cap On At) as (mid & R1 & (R & w & On' & Kp)). fold k in On',Kp.
 assert (L:lin3xt2_site.leftAt (S n0) (lin3xu2_root.bottomOf (fun P=>cascadeBack P j) k U) mid).
 { exists R,w. split;[exact On'|]. fold k. rewrite <-(lin3x05_slot.mark_odd _ Odd). exact Kp. }
 destruct (lin3xt2_site.left_site (S n0) _ mid K L) as (dst & R2 & S2). fold k in S2. exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|].
 rewrite cas_is in S2. exact S2.
Qed.
(* THE WALK over ANY bottom B that the pass reads with growth gr, one visit or two; asks nothing of the contact but x <= AP *)
Theorem walk_bottom n0 z mm (B:list run->list run) f gr : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> (contact k<=AP P)%Z ->
 1<=gr<=4*P+13 ->
 (forall y s,Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
   exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (f,3) (y+gr) e /\ forall X,den (B X) 0inf=o (den X 0inf)) ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) B f).
Proof.
 intros k P Kz P64 BigC Odd Cap Gr Rd V. assert (K:7<=k) by (clear - Kz;lia).
 set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=low k). set (r:=seed k).
 pose proof (lin3w23_marker.last_marker k K P64) as Mq. fold q d r in Mq.
 change (mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q))) in V.
 pose proof (lin3x05_slot.mark_odd C Odd) as Mk.
 assert (Gd:S C<q /\ lin3v13_scan.guardsV d r (S C) (mk2 C) (mm-S C)).
 { rewrite <-Mk. destruct V as [->|(-> & Q2)].
   - destruct (lin3x05_guard.occ_layers k K Mq Odd Cap) as (L1 & L2). fold C q in L1. split;[exact L1|]. replace (S q-S C) with (S (q-S C)) by lia. exact L2.
   - destruct (lin3xf1_root.occ_plusA k K Odd Cap Q2) as (L1 & _ & L2 & _). exact (conj L1 L2). }
 destruct Gd as (Late & Gd).
 assert (Mm:S q<=mm<=S (S q)) by (destruct V as [->|(-> & _)];lia).
 assert (Mh:2*mk2 C<=S C) by (unfold lin3e259_index.markerAt;rewrite Nat.add_1_r;apply Nat.Div0.mul_div_le).
 unfold lin3ya8_z_xt2_prod.WalkG. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xt2_prod.gF]. fold k. fold C q d r P.
 split;[lia|]. split;[lia|]. exists (S (mm-S C)). split;[lia|]. split;[lia|].
 intros fr y s Nf Lo Hi Fs. unfold lin3ya8_z_xt2_prod.walkB in *. cbn [lin3xt2_prod.gU] in *. fold k in Hi|-*. fold P C in Hi|-*.
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 remember (mm-S C) as t eqn:Et. destruct t as [|a];[exfalso;clear - Et Late Mm;lia|].
 set (sc:=lin3e716_iter.savedCount d r (S C) (mk2 C) (S a)) in *.
 change (dP d) with P in *.
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3xs6_z_e727_six.funding 9 fb P (y+sc) 3 s) by (unfold fb,lin3xs6_z_h97_link.frontS in *;destruct fr;[exact Fs|exact Fs|congruence]).
 assert (HP:P<=Pnx P) by (unfold Pnx;clear;lia).
 pose proof (lin3xe3_root.big_up k K) as BP. fold P in BP.
 destruct (lin3xs6_z_v13_scan.rewind_v d r (S C) (lin3i09_trail.root_row_ok k (S C) K ltac:(fold C;lia)) 9%Z (S C) (mk2 C) (S a) ltac:(lia) (le_n _) Gd fb (y+sc) s ltac:(lia)
   ltac:(change (dP d) with P;fold sc;clear - Hi Mh;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with P in M1,Sz. fold sc in Sz.
 assert (Ar:lin3ya8_z_xu3_core.frontX 1 9 P y1 e1).
 { unfold lin3ya8_z_xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S C) (mk2 C))%bool;cbn [lin3xs6_z_v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (Rd y1 e1 ltac:(clear - Sz Lo;lia) ltac:(clear - Sz Hi Mh;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Mh;lia|]. split;[clear - Sz;lia|].
 intro X. rewrite D1,D2. reflexivity.
Qed.
(* C = 1 mod 4: no older word; the rest of the fee always holds the word *)
Theorem rung_read_one k j y s : let P:=upperP k in 7<=k -> rootDate k mod 4=1 -> k+5+j<P -> j<=P/2 -> (contact k<=AP P)%Z -> onStrip P j (contact k) ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (F1,3) (y+(2*P+7)) e /\ forall X,den (casB k j X) 0inf=o (den X 0inf).
Proof.
 intros P K M J J2 Cap On Y Lim Fr.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). fold P in Fl,Fu.
 destruct (root_nums k K Odd) as (Rg & Ch & M4 & _). fold P in Rg,Ch,M4.
 assert (Rm:let '(_,(_,n,T,_)):=cascade P j (contact k) in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) 3).
 { pose proof (rung_facts k j K Odd J J2 Cap On) as Fa. fold P in Fa. destruct (cascade P j (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
   exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4). }
 destruct (rung_read 1 9 k j g 3 y s ltac:(lia) K Odd J J2 Cap On ltac:(lia) Fu Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - fold P in Mg. replace (y+(2*P+7)) with (y+2*P+6+1) by lia. exact Mg.
 - intro X. unfold casB. cbv zeta. rewrite S1. exact (D _).
Qed.
Theorem rung_walk n0 z mm j : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=1 -> k+5+j<P -> j<=P/2 -> (contact k<=AP P)%Z -> onStrip P j (contact k) ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (casR k j F1).
Proof.
 intros k P Kz P64 BigC M J J2 Cap On V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (walk_bottom n0 z mm (casB k j) F1 (2*P+7) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (rung_read_one k j y s ltac:(lia) M J J2 Cap On Y Lim Fr).
Qed.
