(* lin3xv9_walk (lin3xv9, 2026-12-25): THE WALK OF A MISSING ROOT AT AN ODD DATE (AP < contact < toll) over any bottom the next pass reads, one visit or two; twin of lin3xv7_root.walk_bottom (contact <= AP).
   law_over: a root step in the old form rootAtB, for any bottom, is a RootLawG. *)
From L3 Require lin3xe4_layers lin3xv9_layers lin3xv7_root.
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
(* the last contact that is kept lies under AP *)
Lemma last_kept k : 7<=k -> rootDate k mod 2=1 -> (AP (upperP k)<contact k<tollL (upperP k))%Z ->
 (valueAt (low k) (seed k) (rootDate k) (rootDate k/2)<=AP (dP (low k)))%Z.
Proof.
 intros K Odd Pr. pose proof (lin3xe3_root.half_facts k (rootDate k) K Odd) as (E1 & _).
 exact (proj2 (lin3xe3_root.early_bounds k (rootDate k) K Odd Pr (rootDate k/2) ltac:(rewrite E1;lia))).
Qed.
Local Opaque upperP.
Theorem walk_over n0 z mm (B:list run->list run) f gr : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> (AP P<contact k<tollL P)%Z ->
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
 pose proof (last_kept k K Odd Cap) as Kc. fold C d r in Kc.
 assert (Late0:S C<q) by exact (proj1 (lin3xe4_layers.miss_layers k K Mq Odd Kc)).
 assert (Gd:S C<q /\ lin3v13_scan.guardsV d r (S C) (mk2 C) (mm-S C)).
 { split;[exact Late0|]. destruct V as [->|(-> & Q2)].
   - replace (S q-S C) with (S (q-S C)) by lia. exact (lin3xv9_layers.odd_layers k q K Late0 Mq Odd Kc).
   - replace (S (S q)-S C) with (S (S q-S C)) by lia. exact (lin3xv9_layers.odd_layers k (S q) K ltac:(fold C;lia) Q2 Odd Kc). }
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
Theorem law_over n0 (B:list run->list run) f : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 ->
 (forall U c,lin3e786_fields.atRoot (S n0) U c -> exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB (S n0) (B (lin3e786_switch.secondOut k (rootDate k) U)) dst) ->
 lin3ya8_z_xt2_prod.RootLawG n0 (rootDate k) (lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) B f).
Proof.
 intros k K Odd St U c At. destruct (St U c At) as (mid & R1 & (R & w & On' & Kp)). fold k in On',Kp.
 assert (L:lin3xt2_site.leftAt (S n0) (B (lin3e786_switch.secondOut k (rootDate k) U)) mid).
 { exists R,w. split;[exact On'|]. fold k. rewrite <-(lin3x05_slot.mark_odd _ Odd). exact Kp. }
 destruct (lin3xt2_site.left_site (S n0) _ mid K L) as (dst & R2 & S2). fold k in S2. exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
