(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi
 d40_to_r20_jumpc d44_to_e24_end_p1 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_e19_step e17_to_f74_low
 e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget
 e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow
 e445_to_i49_final e448_to_f23_slots e499_to_e512_hit e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e714_to_x04_gap
 e724_to_f80_f23_bottom e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e766_to_xt2_walk e774_to_e775_short
 e774_to_xf2_cut e774_to_xu8_good e775_law_to_law e775_to_w45_switch e775_to_xu2_fall e83_to_e89_tokj e84_to_e714_step ex7_to_xu3_back exi_to_exk_root
 exk_to_xt9_core exv_to_xy0_read f17_to_h93_rows i03_to_zf0_contact i04_to_x47_face i24_to_x05_three m1_to_m2_reent v07_to_xb8_zeron w22_to_xh1_guard
 x11_to_xv9_layers x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod xv7_to_ya4_miss1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation contact := lin3x05_guard.contact.

Module lin3xv9_walk.
(* The walk of a missing root at an odd date (AP < contact < toll) over any bottom that the next pass reads, one visit or two. lin3xv7_root.walk_bottom
   is the same for a contact up to AP. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
(* the last contact that is kept lies under AP *)
Local Notation mk2 := (lin3e259_index.markerAt 2).
Lemma last_kept k : 6<=k -> rootDate k mod 2=1 -> (AP (upperP k)<contact k<tollL (upperP k))%Z ->
 (valueAt (low k) (seed k) (rootDate k) (rootDate k/2)<=AP (dP (low k)))%Z.
Proof.
 intros K Odd Pr. pose proof (lin3xe3_root.half_facts k (rootDate k) K Odd) as (E1 & _).
 exact (proj2 (lin3xe3_root.early_bounds k (rootDate k) K Odd Pr (rootDate k/2) ltac:(rewrite E1;lia))).
Qed.
Local Opaque upperP.
Theorem walk_over n0 z mm (B:list run->list run) f gr : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> (AP P<contact k<tollL P)%Z ->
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
 pose proof (last_kept k K Odd Cap) as Kc. fold C d r in Kc.
 assert (Late0:S C<q) by exact (proj1 (lin3xe4_layers.miss_layers k K Mq Odd Kc)).
 assert (Gd:S C<q /\ lin3v13_scan.guardsV d r (S C) (mk2 C) (mm-S C)).
 { split;[exact Late0|]. destruct V as [->|(-> & Q2)].
   - replace (S q-S C) with (S (q-S C)) by lia. exact (lin3xv9_layers.odd_layers k q K Late0 Mq Odd Kc).
   - replace (S (S q)-S C) with (S (S q-S C)) by lia. exact (lin3xv9_layers.odd_layers k (S q) K ltac:(fold C;lia) Q2 Odd Kc). }
 destruct Gd as (Late & Gd).
 assert (Mm:S q<=mm<=S (S q)) by (destruct V as [->|(-> & _)];lia).
 assert (Mh:2*mk2 C<=S C) by (unfold lin3e259_index.markerAt;rewrite Nat.add_1_r;apply Nat.Div0.mul_div_le).
 unfold lin3xt2_prod.WalkG. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xt2_prod.gF]. fold k. fold C q d r P.
 split;[lia|]. split;[lia|]. exists (S (mm-S C)). split;[lia|]. split;[lia|].
 intros fr y s Nf Lo Hi Fs. unfold lin3xt2_prod.walkB in *. cbn [lin3xt2_prod.gU] in *. fold k in Hi|-*. fold P C in Hi|-*.
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 remember (mm-S C) as t eqn:Et. destruct t as [|a];[exfalso;clear - Et Late Mm;lia|].
 set (sc:=lin3e716_iter.savedCount d r (S C) (mk2 C) (S a)) in *.
 change (dP d) with P in *.
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3e727_six.funding 9 fb P (y+sc) 3 s) by (unfold fb,lin3h97_link.frontS in *;destruct fr;[exact Fs|exact Fs|congruence]).
 assert (HP:P<=Pnx P) by (unfold Pnx;clear;lia).
 pose proof (lin3xe3_root.big_up k K) as BP. fold P in BP.
 destruct (lin3v13_scan.rewind_v d r (S C) (lin3i09_trail.root_row_ok k (S C) K ltac:(fold C;lia)) 9%Z (S C) (mk2 C) (S a) ltac:(lia) (le_n _) Gd fb (y+sc) s ltac:(lia)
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
End lin3xv9_walk.

Module lin3xv9_high.
(* The ladder past AP: an odd root whose contact x lies past AP (15 A > 480 X). The root's residue keeps x at least 14 P + 118 above AP (past_ap), so
   every such root has the slot that the cascade needs (past_slot, high_slot). *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation slots := lin3e720_land.slots.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due.
Local Notation low k := (lin3e257_measured.lowD k 3).
(* No contact lies between AP and AP + 14 P + 118. *)
Local Notation mk2 := (lin3e259_index.markerAt 2).
Lemma past_ap k : 6<=k -> rootDate k mod 2=1 -> (AP (upperP k)<contact k)%Z -> (AP (upperP k)+14*Z.of_nat (upperP k)+118<=contact k)%Z.
Proof.
 intros K Odd Lo. pose proof (root_date k K) as F. pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 destruct (lin3e695_drop.lined_residue (low k) (contact k) (lin3e695_base.root_lined k K) Res Lo) as (Cl & Gt).
 change (lin3e41_tow.dP (low k)) with (upperP k) in Cl,Gt. unfold lin3e695_band.clearDigit in Cl. cbv zeta in Cl.
 set (u:=lin3e15_cross.uD (lin3e41_tow.dcl (low k))) in *. set (b:=Z.of_N (lin3e15_ucls.ub (lin3e41_tow.dcl (low k)))) in *. set (M:=lin3e9_inv.mZ (lin3e41_tow.dh (low k))) in *.
 assert (U0:(0<=u)%Z) by (unfold u;vm_compute;discriminate). assert (B0:(0<=b)%Z) by (unfold b;lia).
 destruct Cl as (_ & Cl). pose proof (lin3e9_inv.mZ_pos (lin3e41_tow.dh (low k))) as M0. fold M in M0.
 set (v:=(contact k-b-AP (upperP k)-u)%Z) in *. assert (V0:(0<v)%Z) by (unfold v;lia).
 replace (AP (upperP k)+u-(contact k-b))%Z with (-v)%Z in Cl by (unfold v;lia).
 pose proof (Z.div_mod (-v) M ltac:(lia)) as D. pose proof (Z.mod_pos_bound (-v) M ltac:(lia)) as Bd.
 assert (Q0:(-v/M<0)%Z) by (apply Z.div_lt_upper_bound;lia). assert (Q:(-v/M<=-1)%Z) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ M ltac:(lia) Q) as Q2. unfold v in *. lia.
Qed.
Theorem past_slot k : 6<=k -> rootDate k mod 2=1 -> (AP (upperP k)<contact k<tollL (upperP k))%Z -> (contact k<=9*scale (upperP k))%Z -> lin3xu2_root.pastSlot k.
Proof.
 intros K Odd Pr Hi. pose proof (past_ap k K Odd (proj1 Pr)) as Lo. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). split;[exact Pr|]. cbv zeta. set (P:=upperP k) in *. set (x:=contact k) in *.
 pose proof (proj1 Rg) as B0. pose proof (lin3e38_sz.UK_R P Rg) as TE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact TE.
 pose proof (lin3xe3_num.toll_U (P-1)) as T1. pose proof (lin3e108_end.UKg_gen (P-1) ltac:((clear - B0 P; lia))) as U1. pose proof (lin3e108_end.AP_UKg (P-1) ltac:(lia)) as A1. rewrite U1 in T1,A1.
 pose proof (lin3xe3_num.toll_U P) as T0. pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0. rewrite U0 in T0.
 pose proof (lin3s7_blk.LpN_S (P-1)) as L1. replace (S (P-1)) with P in L1 by lia.
 pose proof (lin3xe3_num.kap_small P) as K0. pose proof (lin3xe3_num.kap_small (P-1)) as K1.
 change (4^Z.of_nat P)%Z with (scale P) in *. lia.
Qed.
(* some landing of the contact: the exit slot of the older marker *)
Lemma high_slot k : 6<=k -> rootDate k mod 2=1 -> lin3xu2_root.pastSlot k -> exists a b G,highSlot (upperP k) (contact k) a b G.
Proof.
 intros K Odd (Pr & Lo & Hi). pose proof (root_date k K) as F.
 destruct (lin3xu2_root.high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & _). cbv zeta in Scan,LP.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (rs:=lin3e594_prefix.saved d r (rootDate k) (markerAt 2 (rootDate k))) in *. set (a:=lin3e570_row.rowIn d r (rootDate k)) in *.
 destruct (lin3e669_origin.bottom_ready k K) as [V _]. fold d r in V.
 pose proof (lin3e669_align.floor_value d r (rootDate k) 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r (rootDate k) (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo d) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (enter_row d a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP d)) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & u & b & G & _ & _ & Sl & _).
 change (lin3e41_tow.dP d) with (upperP k) in Sl,LP. rewrite LP in Sl. exists u,b,G. exact Sl.
Qed.
Local Opaque upperP.
Definition highB k (i:nat) (X:list run) : list run := let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in
 match a with Some g => highBack P i (contact k) g (runsB P b X) | None => [] end.
Definition highR k (i:nat) (f:lin3f27_link.front) : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (highB k i) f.
Lemma odd_one m : m mod 4=1 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Lemma odd_three m : m mod 4=3 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
End lin3xv9_high.

Module lin3xv9_three.
(* The ladder past AP at C = 3 mod 4.  The rest of the fee is smaller here (the older word stands behind); rung 0 has room only up to 15 A = 399.9 X.
   rung_low: on every strip S i the lowered charge A' has 15 A' <= 382 X (15 A' = 15 A - 160 X (1 - 4^-j), 15 A <= (512 - 40 / 4^j) X), so the room of rung 0 is always there (lin3xv7_three.three_room) and grows with the rung.
   high_read_three, high_walk_three: the reading and the part on every strip past AP. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due.
Lemma rung_low P i x : (S i<P)%nat -> x mod 4=3 -> onStrip P (S i) x -> 150*lin3e772_index.chargeAt P (lowered P (S i) x)<=3999*scale P.
Proof.
 intros J X3 On. pose proof (lowered_seed P (S i) x) as E. destruct On as [Lo Hi]. rewrite (lin3xu2_seed.raise_last (S i) P ltac:(lia)),Z.add_assoc,<-E in Hi.
 pose proof (lin3xu2_seed.raise_closed (S i) P ltac:(lia)) as R. pose proof (lin3xu9_mark.scale_mono (S P-S i) P ltac:(lia)) as M. pose proof (scale_pos P) as X0. replace (S (P-S i))%nat with (S P-S i)%nat in Hi by lia. rewrite (scaleS P) in R.
 unfold lin3e775_seed.lowStart in *. lia.
Qed.
Local Close Scope Z_scope.
End lin3xv9_three.

Module lin3xx3_deep.
(* The fall of lin3xv9_deep after P - f drops, for any floor f. Register only. *)
Import List lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3e775_mark lin3r_rules lin3r_round
 lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk
 lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end
 lin3e24_law lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue
 lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk
 lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Notation deep_marks := lin3xv9_deep.deep_marks.
Local Opaque KR.
Definition deepFall P f x : Prop := let '(_,(q,_,T,_)):=cascadeH P (P-f-1)%nat x in T+8*Z.of_N (LpN q)+6+scale f<=0.
Theorem deep_numbers P f h x a b G : lin3xx3_fit.floorOK P f -> RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+(P-f)%nat<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> deepFall P f x ->
 let '(ws,(q,n,T,v)):=cascadeH P (P-f-1)%nat x in
 length (sixLabel P::ws)=(P-f)%nat /\ (f+1<=n<=P)%nat /\ (q+n=P+f)%nat /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P)) (ws++[v]) /\
 scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P) /\ (-T-8*Z.of_N (LpN q)-6) mod 4=2 /\ fellAll q T.
Proof.
 intros Fo R M4 H2 J W Sl Hi X0 Deep.
 pose proof (KR_R P R) as KE. pose proof (AP_R P R) as AE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:(2*f<=P)%nat) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia). clear Fl2.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 4 ltac:(clear;lia)) as D4. pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_pos f) as H0. pose proof (scale_mono f P ltac:(lia)) as Hf.
 pose proof (LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh.
 pose proof (deep_marks P h x a b G (P-f-1)%nat (scale f+2) (64*(scale P*scale P)) H2 ltac:(clear - D4 Fl3 J M4 P0;lia) W Sl Hi ltac:(replace (P-S (P-f-1)%nat)%nat with f by (clear - D4 Fl1 Fl3 M4 P0;lia);(clear - D4 Fl3 H0 Lh M4 P0;lia)) ltac:(clear - Bg D4 Fl1 Fl3 H2 Hf J KE LA Lh M4 NA X0 XX;lia) ltac:(clear - Bg LA XX;lia)) as V.
 unfold deepFall in Deep. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]]. destruct V as (F & St & (Ed & T4) & All).
 destruct F as (Len & _ & _ & N & Q & _). replace (S (P-f-1)%nat) with (P-f)%nat in * by (clear - D4 Fl3 M4 P0;lia). assert (Qe:(q+n=P+f)%nat) by lia.
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. rewrite scaleS in Lq. pose proof (scale_pos q) as Q0. pose proof (scale_pos n) as N0.
 assert (Nl:(f+1<=n)%nat).
 { destruct Ed as [->|Ed];[lia|]. rewrite scaleS in Ed. destruct (le_lt_dec (f+1) n) as [Y|Y];[exact Y|exfalso].
   assert (Mn:scale (S n)<=scale q) by (apply scale_mono;lia). rewrite scaleS in Mn. lia. }
 split;[exact Len|]. split;[(clear - N Nl;lia)|]. split;[exact Qe|]. split;[exact All|]. split;[split;[lia|]|split].
 - destruct Ed as [->|Ed].
   + destruct St as (_ & (_ & Tr) & _). replace (P-P)%nat with 0%nat in Tr by (clear - Nl;lia). change (scale 0) with 1 in Tr. pose proof (raise_nonneg (P-f)%nat P) as Rn. unfold lowStart,chargeAt in Tr. lia.
   + rewrite scaleS in Ed. pose proof (scale_mono n P ltac:(clear - N;lia)). lia.
 - assert (Z4:exists c,T=4*c) by (exists (T/4);pose proof (Z.div_mod T 4 ltac:(clear;lia));(clear - Nl Q Qe T4;lia)). destruct Z4 as (c & ->).
   replace (-(4*c)-8*Z.of_N (LpN q)-6) with (2+(-c-2*Z.of_N (LpN q)-2)*4) by ring. rewrite Z.mod_add by (clear;lia). reflexivity.
 - unfold fellAll. lia.
Qed.
(* where it fails *)
Theorem deep_window P f h x a b G : lin3xx3_fit.floorOK P f -> RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+(P-f)%nat<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> ~deepFall P f x ->
 exists t,(t<P)%nat /\ 8*scale (P-t)-160*scale (f+t)<scale t*(15*chargeAt P x-512*scale P)<8*scale (P-t)+15*scale f+50.
Proof.
 intros Fo R M4 H2 J W Sl Hi X0 Not.
 pose proof (KR_R P R) as KE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:(2*f<=P)%nat) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia). clear Fl2. change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_pos f) as H0. pose proof (scale_mono f P ltac:(lia)) as Hf.
 pose proof (LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh.
 pose proof (scale_mono f (P-S (P-f-1)%nat) ltac:(lia)) as Hm. pose proof (LpN_Z (P-S (P-f-1)%nat)) as Lm. fold (scale (S (P-S (P-f-1)%nat))) in Lm. rewrite scaleS in Lm.
 pose proof (deep_marks P h x a b G (P-f-1)%nat (scale f+2) (64*(scale P*scale P)) H2 ltac:(clear - Fl3 J P0;lia) W Sl Hi ltac:(clear - Fl3 Hm Lh Lm P0;lia) ltac:(clear - Bg D2 Fl3 Hf KE LA Lh NA P0 X0 XX;lia) ltac:(clear - Bg LA XX;lia)) as V.
 unfold deepFall in Not. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]]. destruct V as (F & St & _).
 destruct F as (_ & _ & _ & N & Q & _). replace (S (P-f-1)%nat) with (P-f)%nat in * by lia. exists (P-n)%nat. split;[lia|].
 destruct St as (_ & (_ & E) & Ng & _). pose proof (raise_closed (P-f)%nat P ltac:(lia)) as A.
 replace (P-(P-n))%nat with n by (clear - D2 Fl1 Fl3 N P0 Q;lia). replace (f+(P-n))%nat with (P-n+f)%nat by lia.
 assert (S1:scale (S P-(P-f)%nat)=4*scale f).
 { rewrite <-scaleS. f_equal. clear - Fl1 Fl3 P0;lia. }
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. assert (Up:scale (P-n)*scale (S P-(P-f)%nat)=scale (S q)) by (rewrite <-scale_add;f_equal;(clear - D2 Fl1 Fl3 N P0 Q;lia)).
 rewrite scale_add. unfold marginSize in Ng. pose proof (scale_pos (P-n)) as Y0.
 set (y:=scale (P-n)) in *. set (Rr:=raise P (P-f)%nat) in *. set (u:=scale (S P-(P-f)%nat)) in *. set (c:=chargeAt P x) in *. set (X:=scale P) in *. set (hh:=scale f) in *.
 rewrite scaleS in A. fold X in A. unfold lowStart in E. fold X c in E.
 assert (F1:15*T-8*scale n=y*(512*X-15*c)-40*(y*u)).
 { rewrite E. replace (15*(24*X-c+Rr)-8*X) with (512*X-15*c-40*u) by lia. ring. }
 assert (G0:y*u=4*(y*hh)) by (rewrite S1;ring). rewrite Up in F1,G0.
 replace (y*(512*X-15*c)) with (-(y*(15*c-512*X))) in F1 by ring. clear - D2 E F1 Fl1 Fl3 G0 Lq Ng Not P0 Rr S1 Up X c hh u y;lia.
Qed.
End lin3xx3_deep.

Module lin3xx3_high.
(* The ladder past AP at an odd root, for every strip S i with S i + f <= P, f any floor (lin3xx3_fit.floorOK): numbers, reading and walk at C = 1
   (high_facts, high_read, high_walk) and at C = 3 mod 4 (high_read_three, high_walk_three). *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation highB := lin3xv9_high.highB.
Local Notation highR := lin3xv9_high.highR.
Local Notation high_slot := lin3xv9_high.high_slot.
Local Notation odd_one := lin3xv9_high.odd_one.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due upperP.
Theorem high_facts k f i : let P:=upperP k in let x:=contact k in 6<=k -> rootDate k mod 2=1 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length (sixLabel P::ws)=S i /\ 1<=n<=P /\ q=P-S i+(P-n) /\ Forall (lin3xx3_fit.fitF P f) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 intros P x K Odd J J2 Fo Ps On. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P x in Rg,Ch,M4,X3,X0.
 destruct (high_slot k K Odd Ps) as (a & b & G & Sl). fold P x in Sl. destruct Ps as (Pr & _). fold P x in Pr.
 pose proof (root_date k K) as F. pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 pose proof (lin3xu2_enter.windowed_root k x ltac:(clear - K;lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(first [clear - AE Bg J J2 K LA NA Odd P Pr X0 X3 x; nia | clear - AE Bg J K LA NA P Pr X0 X3 x; nia | nia])).
 assert (Lo:(p4 f+2<=6*Z.of_N (LpN (P-S i))+2)%Z).
 { pose proof (lin3e35_hcr.pow4_L (P-S i)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono f (P-S i) ltac:(lia)) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-S i)). pose proof (lin3e35_kap.LpN_lin (P-S i)). lia. }
 assert (Hx:(15*(4*x)<=512*scale P)%Z).
 { pose proof (proj1 (strip_edges P (S i) x ltac:(lia)) On) as [_ E]. pose proof (scale_pos (S i)) as Y0. unfold lin3e772_index.chargeAt in E.
   destruct (Z_le_gt_dec (15*(4*x)) (512*scale P)) as [G0|G0];[exact G0|exfalso].
   assert (E2:(512*scale P*scale (S i)<=15*(12*Z.of_nat P+16+4*x)*scale (S i))%Z) by (apply Z.mul_le_mono_nonneg_r;(first [clear - Bg G0 P Y0 x; lia | clear - Y0; lia | lia])).
   replace ((512*scale (S i)-40)*scale P)%Z with (512*scale P*scale (S i)-40*scale P)%Z in E by ring. pose proof (scale_pos P). clear - Bg E E2 LA P X3 x;lia. }
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P (k+5) x a b G i (p4 f+2)%Z (64*p4 (Pnx P))%Z ltac:((clear - K; lia)) J (lin3xu9_cast.fam_windowed P (k+5) x W) Sl On Lo
   ltac:((clear - AE Bg Hf Hx KE LA NA P Pn Pr Sq X3 x; lia)) ltac:((clear - Bg LA P Pn Sq; lia))) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All)). pose proof Fl as (Len & _ & _ & N & Q & _).
 destruct (lin3xv7_num.lowered_band P (S i) x ltac:(clear - J K P;lia) X3 On) as (_ & LoY & _).
 assert (Y0:(0<=lowered P (S i) x)%Z) by (unfold lin3e772_index.chargeAt in LoY;(clear - Bg J K LA LoY NA P x;lia)).
 destruct (lin3xv7_num.rung_token P (S i) x n T _ q v Rg Ch M4 ltac:(clear - J K P;lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[(clear - J K N P Q; lia)|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - rewrite Forall_map. cbn [List.app]. constructor.
   + unfold lin3xx3_fit.fitF. pose proof (lin3f27_link.p4_nonneg f). unfold sixLabel. (clear - Bg Hf LA P Pn Sq; lia).
   + eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xx3_fit.fitF. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg f);(clear - H Hm J K P;lia)). clear - Hm P;lia.
 - unfold lin3xx3_fit.fitF. rewrite (lin3xv7_root.p4_scale P) in Tk. clear - Bg Hf J K P Tk;lia.
 - exact (lin3xv7_num.lowered_stop P (S i) x n T _ q v ltac:((clear - J K P; lia)) ltac:((clear - J K P; lia)) X3 On Fl Nl).
Qed.
(* the reading, any fee whose rest holds the word of the rung itself (size 2P + 1 - i) with residue r *)
Theorem high_read x0 mg k f i g r y s : let P:=upperP k in let x:=contact k in x0<=1 -> 6<=k -> rootDate k mod 2=1 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) x ->
 (let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) r) ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros P x X01 K Odd J J2 Fo Ps On Rm R0 R1 Y Lim Fr. pose proof (high_facts k f i K Odd J J2 Fo Ps On) as Fa. fold P x in Fa.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _). fold P in Rg,M4. pose proof (proj1 Rg) as Big.
 unfold highBack. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length] in *;(clear - J K Len P;lia)).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-S i)) by (clear - Big J K N P Q;lia).
 exact (lin3xx3_fit.read_drops x0 mg P f m0 ms (2*P+2-S i) _ _ r y s X01 Fo R0 R1 All Tk T0 ltac:(clear - Big J J2 K P;lia) ltac:(rewrite Lm;(clear - Big J K P;lia)) Rm Y Lim Fr).
Qed.
Theorem high_walk n0 z mm f i : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=1 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (highR k i F1).
Proof.
 intros k P Kz P64 BigC M J J2 Fo Ps On V. assert (K:6<=k) by lia. pose proof (odd_one _ M) as Odd. pose proof (proj1 Ps) as Cap. cbv zeta in Cap. fold P in Cap.
 apply (lin3xv9_walk.walk_over n0 z mm (highB k i) F1 (2*P+7) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V]. fold k P.
 intros y s Y Lim Fr. destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). fold P in Fl,Fu.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & _). fold P in Rg,Ch,M4.
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 3).
 { pose proof (high_facts k f i K Odd J J2 Fo Ps On) as Fa. fold P in Fa. destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & N & Q & _ & _ & _ & Cb & C4 & _). subst q.
   exact (lin3xv7_num.rung_rest P (S i) n T g 3 ltac:(clear - J Kz P k;lia) ltac:(clear - J Kz P k;lia) N ltac:(clear;lia) Fu (proj1 Cb) (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4)). }
 destruct (high_read 1 9 k f i g 3 y s ltac:(lia) K Odd J J2 Fo Ps On Rm ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - fold P in Mg. replace (y+(2*P+7)) with (y+2*P+6+1) by lia. exact Mg.
 - intro X. unfold highB. cbv zeta. rewrite S1. exact (D _).
Qed.
Theorem high_read_three k f i y s : let P:=upperP k in 6<=k -> rootDate k mod 4=3 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (FV,3) (y+(4*P+13)) e /\ forall X,den (lin3xv9_high.highB k i X) 0inf=o (den X 0inf).
Proof.
 intros P K M J J2 Fo Ps On Y Lim Fr.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *. fold P in L,Pb,Rb,S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (high_facts k f i K Odd J J2 Fo Ps On) as Fa. fold P in Fa.
 destruct (lin3xv7_num.lowered_band P (S i) (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 1).
 { destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & Nn & Qe & _ & _ & _ & Cb & _ & Sk & St). subst q.
   refine (lin3xv7_num.rung_rest P (S i) n T g 1 ltac:(clear - L P;lia) ltac:(clear - J K P;lia) ltac:(exact Nn) ltac:(clear;lia) _ (proj1 Cb) _);[exact Fu|]. exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;(clear - Bg LoY NA P Y3;lia)) LoY (lin3xv9_three.rung_low P i _ ltac:(clear - J K P;lia) X3 On) Sk St). }
 destruct (high_read 1 9 k f i g 1 y s ltac:(clear;lia) K Odd J J2 Fo Ps On Rm ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 fold P in M1. pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3xu3_core.lone_word (9+1) P 0 (y+2*P+6+1) e1 gf ltac:(clear;lia) ltac:(clear;lia) L M4 Ch ltac:(clear - L P Y;lia) ltac:(clear - L Lim P;lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
 - replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv9_high.highB. cbv zeta. rewrite S3. fold P. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem high_walk_three n0 z mm f i : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (lin3xv9_high.highR k i FV).
Proof.
 intros k P Kz P64 BigC M J J2 Fo Ps On V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (lin3xv9_walk.walk_over n0 z mm (lin3xv9_high.highB k i) FV (4*P+13) Kz P64 BigC Odd (proj1 Ps) ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (high_read_three k f i y s ltac:(lia) M J J2 Fo Ps On Y Lim Fr).
Qed.
End lin3xx3_high.
