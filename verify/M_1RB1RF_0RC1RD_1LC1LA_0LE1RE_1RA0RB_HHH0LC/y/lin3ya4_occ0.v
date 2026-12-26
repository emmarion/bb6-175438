(* lin3ya4_occ0, by hand (stage lin3ya4): THE CHILD STEP BEHIND AN OCCUPIED ROOT OF ANY PRICE UP TO AP, C odd.
   sweep_occ : lin3ya4_rear0.RootSweep at date C+1 with the marker of date C (twin of sweep_miss, lin3ya4_miss0.sweep_left; from lin3x05_child.occ_sweep).
   gen_sweep : lin3ya4_miss0.gen_left with RootSweep as the premise (gen_left is the instance: missing root).
   gap_read, head_edge, gen_edge : the root whose rear is one gap with exit front FE and which walks row two once more (C = 3 mod 4, date C+1): row two is read one call later (lin3ya4_late.TwoLate).
   edge_law : that root's law, 15 A <= 352 X and 4 contact <= 23 X (lin3ya6_parts.occ_three23_B with lin3ya6_again.any_again), as in lin3xv7_cover.three_edge_ok.
   No level cap; no level, no step bound; not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xt2_prod lin3ya8_z_xt2_prod lin3xs6_z_w37_chain lin3xs6_z_v23_chain lin3xs6_z_x32_frame lin3xt3_two lin3ya8_z_xs4_kid lin3ya4_prop lin3xv2_kid lin3v19_hbot lin3f16_older lin3e38_lvl lin3f27_link lin3xs6_z_f27_link lin3e786_switch lin3e786_test lin3e786_fields lin3e83_law lin3e705_end lin3f79_base lin3i22_rear lin3v05_end lin3w23_marker lin3x05_guard lin3x05_slot lin3e671_law lin3e714_train lin3e659_bound lin3e257_measured lin3e504_hist lin3e259_index lin3e716_iter lin3e669_origin lin3e663_drift lin3e663_rate lin3e573_order lin3e9_unit.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e223_place lin3e20_zone lin3e35_kap lin3e699_guard.
From L3 Require lin3ya0_width lin3ya4_gen lin3ya4_genp lin3ya4_rear0.
From L3 Require lin3ya4_miss0 lin3ya4_late lin3x05_child lin3x05_site lin3e718_law lin3xv7_slot lin3xv7_root lin3xs6_z_e714_step lin3e136_foldv lin3e131_foldw lin3e123_tg lin3x11_debris lin3e707_cost lin3xu3_core lin3ya6_parts lin3ya6_again lin3ya6_k3 lin3xs4_roots lin3xs4_product lin3e729_slots lin3e720_land lin3x05_one lin3e93_sweep lin3e105_skel lin3e38_sz lin3xv7_cover lin3xv5_cover.
From L3 Require lin3xs6_z_f23_read lin3xs6_z_i06_rear lin3xs6_z_f10_guard lin3xe3_root.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation F1 := lin3f27_link.F1.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation contact := lin3x05_guard.contact.
Local Notation limit := lin3e714_train.limit.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation run := lin3b2_rle.run.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation RootSweep := lin3ya4_rear0.RootSweep.
Theorem sweep_occ k : 7<=k -> (64<=pK k)%Z -> rootDate k mod 2=1 -> (contact k<=AP (upperP k))%Z -> RootSweep k (S (rootDate k)) (mk2 (rootDate k)).
Proof.
 intros K Pk Odd Cap. pose proof (lin3w23_marker.last_marker k K Pk) as Lm. set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=lowD k 3) in *. set (r:=due k 0) in *.
 destruct (lin3x05_child.occ_sweep k K Lm Odd Cap (lin3xv2_kid.occ_gap_always k K Pk Odd)) as (Cq & Mb & Sw). fold C d r q in Cq,Mb,Sw. rewrite <-(lin3x05_slot.mark_odd _ Odd).
 split;[fold C;lia|]. split;[exact Cq|]. split;[exact Mb|]. split;[exact Sw|]. fold q d r. intro Ln.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (lin3e669_origin.bottom_ready k K) as [V A]. fold d r in V.
 replace (S q-S C) with (S (q-S C)) by lia.
 intros a J. destruct (Nat.eq_dec a (S (q-S C))) as [E|E];[|exact (Sw a ltac:(lia))].
 subst a. pose proof (Ready (S (q-S C))) as Kp. cbv zeta. fold d r. cbn [lin3e716_iter.savedCount] in *.
 replace (S C+S (q-S C)) with (S q) in * by lia. replace (S C+(q-S C)) with q in * by lia.
 split;[exact Ln|]. split;[|split;[exact Kp|exact (lin3e718_law.previous_valid k q K)]].
 destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
 pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
 change (lin3e663_rate.retreat 0) with 17 in Dn. lia.
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation none := lin3ya4_prop.none.
Local Notation TwoKid := lin3ya4_prop.TwoKid.
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Local Notation leftTail := lin3ya4_miss0.leftTail.
Local Notation lawF := lin3ya4_miss0.lawF.
Local Opaque lin3e223_place.upperP rootDate lastTurn PK.
(* the entry, a root law read with row two at any call Cr *)
Theorem site_any (B:list run->list run) f Cr n0 TD : let n:=S n0 in let k:=level n in 7<=k -> lin3e786_test.secondOK k=true ->
 lin3ya8_z_xt2_prod.RootLawG n0 Cr (lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) B f) -> lin3ya4_rear0.RearLaw n TD ->
 lin3ya4_gen.SiteG n (leftTail (fun U=>B (lin3e786_switch.secondOut k Cr U)) n TD).
Proof.
 intros n k K S2 Ro Law U c Bt. destruct (lin3e786_fields.to_root n U c K (proj1 (lin3e786_test.second_decides k K) S2) Bt) as (root & P & At).
 destruct (Ro U root At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Go) Run) End).
Qed.
Theorem gen_sweep n0 z hh cb (B:list run->list run) f rb mg fr3 (src:Q*tape) : let n:=S n0 in let k:=level n in let C:=rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> 12<=C -> C+4<=lastTurn k -> RootSweep k (S C) (mk2 C) ->
 lin3ya8_z_xt2_prod.RootLawG n0 C (lin3xt2_prod.mkG (S C) (mk2 C) B f) -> lawF (fun U=>B (lin3e786_switch.secondOut k C U)) f k rb -> rb<=6*upperP k+18 ->
 lin3ya4_rear0.RearStop n hh cb -> TwoKid n mg fr3 -> lin3ya4_genp.KidRowsG n0 z none none mg fr3 -> c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k C Kz K4 Z1 C12 Cq Sw Ro Bot Rb (Sz & TD & Law & Stop) Two (Ok & Rows) Start Nx. assert (K:7<=k) by (clear -Kz;lia).
 destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw & Ps).
 pose proof (lin3ya4_miss0.head_left _ f n z TD hh cb rb mg fr3 Kz (proj1 Sz) (Stop _ _ Sw) Rb Bot C12 Cq (Two f)) as Head.
 destruct (lin3ya4_gen.gen_step _ _ n0 z _ hh _ cb _ _ fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz) (site_any B f C n0 TD K Ok Ro Law) Head Rw Ps Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
(* one gap at the end of the root row, front FE on both sides *)
Definition gapF (BU:list run->list run) k : Prop := let P:=upperP k in
 forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> lin3xs6_z_f27_link.frontAt 19 P lin3f27_link.FE y e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ lin3xs6_z_f27_link.frontAt 21 (Pnx P) lin3f27_link.FE (S y) e' /\
  den (BU U) 0inf=obj (den (lin3e786_switch.secondOut k (S (rootDate k)) U) 0inf).
Theorem head_edge (BU:list run->list run) n z TD hh cb mg3 fr3 : let k:=level n in let C:=rootDate k in let P:=upperP k in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD (S C) (mk2 C) hh cb -> gapF BU k -> 12<=C -> C+4<=lastTurn k ->
 lin3ya4_late.TwoLate n mg3 fr3 -> lin3xs6_z_w37_chain.childHeadX none none n (leftTail BU n TD) hh (6*P+18) cb mg3 fr3.
Proof.
 intros k C P Kz C0 Pass Bot L12 Cq3 (R3 & Two). assert (K7:7<=k) by lia.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k. set (q:=lastTurn k). fold C P. intros U h a t g R Fb Td Pay.
 destruct (Pass (BU U) h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I. set (uu:=lin3e705_end.turnsLeft (S n) hh) in *.
 pose proof (lin3v19_hbot.turns_small n hh) as U1. fold k uu in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls. fold q in Cq3.
 assert (Tq:S (q-S C)<=P0K k+1) by lia.
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976.
 Local Transparent lin3e223_place.upperP PK.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 Local Opaque lin3e223_place.upperP PK.
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F976 C0;unfold Pnx;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1. pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2. clear -Up M1 M2 EP EK C0. nia. }
 destruct (Bot U y e Y4 Yhi Rw) as (o2 & l2 & e2 & Path & Mg21 & I2). fold C P in Mg21,I2. set (y2:=S y) in *.
 assert (ES:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;ring).
 destruct (Two U y2 e2 ltac:(fold k P;unfold y2;clear -Low E4 Yhi C0;lia) Mg21) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
 fold k C in D3. unfold lin3xt3_two.twoGrow in W3. cbv zeta in W3. fold k in W3. fold C P in W3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[exact R3|]. split;[exact M3|].
 assert (Y3:y2<=limit P+P+2) by (unfold y2;clear -Yhi;lia).
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,none. cbv zeta. fold k q C P uu. split;[apply Nat.max_lub;[clear;lia|unfold y2 in W3;clear -Low ES W3;lia]|assert (PP:Pnx P=4*P+8) by (unfold Pnx;lia);unfold y2 in W3;clear -Yhi W3 PP;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold k q C P uu;assert (PP:Pnx P=4*P+8) by (unfold Pnx;lia);unfold y2 in W3;clear -Up ES W3 PP F976;lia|]. rewrite I,I2,D3. reflexivity.
Qed.
Theorem gen_edge n0 z hh cb (B:list run->list run) mg fr3 (src:Q*tape) : let n:=S n0 in let k:=level n in let C:=rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> 12<=C -> C+4<=lastTurn k -> RootSweep k (S C) (mk2 C) ->
 lin3ya8_z_xt2_prod.RootLawG n0 (S C) (lin3xt2_prod.mkG (S C) (mk2 C) B lin3f27_link.FE) -> gapF (fun U=>B (lin3e786_switch.secondOut k (S C) U)) k ->
 lin3ya4_rear0.RearStop n hh cb -> lin3ya4_late.TwoLate n mg fr3 -> lin3ya4_genp.KidRowsG n0 z none none mg fr3 -> c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> lineStep n z src.
Proof.
 intros n k C Kz K4 Z1 C12 Cq Sw Ro Bot (Sz & TD & Law & Stop) Two (Ok & Rows) Start Nx. assert (K:7<=k) by (clear -Kz;lia).
 destruct (Rows hh cb Sz) as (fo & ws & yhi & Rw & Ps).
 pose proof (head_edge _ n z TD hh cb mg fr3 Kz (proj1 Sz) (Stop _ _ Sw) Bot C12 Cq Two) as Head.
 destruct (lin3ya4_gen.gen_step _ _ n0 z _ hh _ cb _ _ fo ws yhi src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz) (site_any B _ (S C) n0 TD K Ok Ro Law) Head Rw Ps Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
End WidthS.
(* THE EDGE ROOT: C = 3 mod 4, 16 X < A up to 4 contact <= 23 X *)
Definition edgeB k : list run->list run := lin3e729_slots.slotRuns (upperP k) (lin3e720_land.slots k (S (rootDate k))).
Theorem edge_law n0 z : let k:=level (S n0) in k=z+7 -> rootDate k mod 4=3 -> (4*contact k<=23*4^Z.of_nat (upperP k))%Z ->
 (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z /\ (0<=contact k)%Z /\ (contact k mod 4=3)%Z /\
 lin3ya8_z_xt2_prod.RootLawG n0 (S (rootDate k)) (lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (edgeB k) lin3f27_link.FE).
Proof.
 intros k Kz M H. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv7_cover.odd_three _ M) as Odd. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0).
 pose proof (lin3e38_sz.n_A (upperP k) Rg) as NA. pose proof (proj1 Rg) as B9.
 assert (Hl:(15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z) by (pose proof (lin3xv7_cover.small_level (upperP k) B9) as Sm;lia).
 split;[exact Hl|]. split;[exact X0|]. split;[exact X3|].
 pose proof (lin3ya6_k3.three_price k K M Hl) as Pr.
 assert (L:lin3ya6_parts.RootLawAgain n0 (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE))).
 { apply (lin3ya6_parts.occ_three23_B n0 K M Pr). cbv zeta. fold k.
   change (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) with (contact k).
   assert (E4:exists y,(4^Z.of_nat (upperP k)=16*y)%Z) by (exists (4^Z.of_nat (upperP k-2))%Z;replace (Z.of_nat (upperP k)) with (2+Z.of_nat (upperP k-2))%Z by lia;apply Z.pow_add_r;lia).
   destruct E4 as (y & Ey). fold k. set (Y:=(4^Z.of_nat (upperP k))%Z) in *. assert (D:(4*contact k+4<=23*Y)%Z) by lia.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (256*Y) ltac:(lia) D) as D2. replace (256*Y*(4*contact k+4))%Z with (1024*Y*contact k+1024*Y)%Z in D2 by ring. replace (256*Y*(23*Y))%Z with (5888*(Y*Y))%Z in D2 by ring. unfold lin3x05_guard.contact in *. cbv zeta in *. lia. }
 intros U1 c At. destruct (L _ _ c (lin3ya6_again.any_again k U1 K M (lin3x05_one.root_large k K)) (lin3ya6_parts.root_bare n0 U1 c At)) as (dst & R & S1). exists dst. split;[exact R|].
 revert S1. unfold lin3ya8_z_xt2_prod.rearG,lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF].
 fold k. rewrite (lin3x05_slot.mark_odd _ Odd). exact (fun X=>X).
Qed.
Theorem gap_read k : 7<=k -> rootDate k mod 4=3 -> (0<=contact k)%Z -> (contact k mod 4=3)%Z -> (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z ->
 gapF (fun U=>edgeB k (lin3e786_switch.secondOut k (S (rootDate k)) U)) k.
Proof.
 intros K M X0 X3 W. destruct (lin3xv7_slot.slot_edge k K M X0 X3 W) as (m & G & Sl & G3 & Gb). unfold gapF. cbv zeta. set (P:=upperP k) in *. pose proof (lin3xe3_root.big_up k K) as Big. fold P in Big.
 intros U y s Y Lim H. set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(lin3e93_sweep.p4 P<=lin3e93_sweep.p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 unfold lin3xs6_z_f27_link.frontAt in H. cbn [lin3f27_link.fK lin3f27_link.fH] in H.
 pose proof (lin3xs6_z_f23_read.lift_any 19 (lin3e93_sweep.p4 P) Q lin3e93_sweep.KE 0 y 3 s ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
 destruct (lin3xs6_z_e714_step.bank_marker (19+1) (lin3e93_sweep.p4 Q) lin3e93_sweep.KE 0 y 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];lia) ltac:(lia)) as (a & E & V).
 change (lin3e105_skel.rN G) with (lin3e105_skel.rN G) in G3. rewrite G3 in V.
 do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 0 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split.
 - unfold lin3xs6_z_f27_link.frontAt. exact (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) V).
 - unfold edgeB. rewrite Sl. reflexivity.
Qed.
