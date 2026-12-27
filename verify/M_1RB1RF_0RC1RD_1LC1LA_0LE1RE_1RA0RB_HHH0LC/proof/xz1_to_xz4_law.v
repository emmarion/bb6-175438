(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e259_to_i38_budget
 e26_to_e485_digits e27_to_xv8_fall e305_to_e311_small e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e772_index
 e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final e448_to_f23_slots e491_to_e706_join e51_to_e93_frz e565_to_exv_law
 e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap e725_space_to_space
 e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e766_to_xt2_walk e774_to_xf2_cut e775_to_xu2_fall e84_to_e714_step
 exi_to_exk_root exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f14_to_v16_word f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot
 i03_to_zf0_contact i12_to_w12_guards w14_to_xf5_mark w22_to_xh1_guard x11_to_xv9_layers x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep
 xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya4_miss1 xv9_to_xw4b_read xx3_to_xz3_train xx3_to_xz4_read xy4_to_xz4_num xz1_saved_to_strip xz1_to_zg_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.

Module lin3xz1_miss.
(* The missed (leaning) row whose date is one before its last date. The row (d,r), the date x and the index i are arguments.
   missDate : lin3xv4_link.leanDate at the last date S x: no S x < m, no marker 0 before the last date. miss_read, miss_read1 : its slot is read from FE
   or KV (exit leanFront) and from F1 (exit missF1; miss_one: by either register). miss_visit : the visit, up to the last date S x, in any clock. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition missDate d r (x i:nat) : Prop := let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat (dP d))%Z in
 lin3e42_fast.RegA (dP d) /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ x<S x /\ 12<=x /\
 (dM d<y)%Z /\ (AP (dP d)<y)%Z /\ (100*y<=1066*X)%Z /\ (x mod 2=0 -> (867*X<=100*y)%Z) /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition missF1 (x:nat) : lin3f27_link.front := match x mod 4 with 1 => lin3f27_link.FE | 2 => lin3f27_link.FV | _ => lin3f27_link.F1 end.
Section Miss.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : missDate d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma core : lin3zg_row.rowCore d r x i.
Proof.
 destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _). cbv zeta in A7,A8,A9. pose proof (lin3zg_row.forms _ A1) as (Fa & Ft & S0).
 assert (Y0:(0<=y)%Z) by lia. assert (Yt:(y<tollL P)%Z) by lia.
 exact (conj A1 (conj A2 (conj A3 (conj (fun _=>A4 ltac:(lia)) (conj A6 (conj A7 (conj Y0 Yt))))))).
Qed.
Local Notation half_le := (lin3zg_row.half_le x).
Local Notation forms := (lin3zg_row.forms _ (proj1 core)).
Local Notation marks := (lin3zg_row.marks d r x i core).
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Lemma band : (AP P<y<tollL P)%Z.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & B & _). destruct forms as (_ & T & S0). lia. Qed.
Lemma even_over : x mod 2=0 -> 976<=P /\ (lin3xe3_num.overrun P y<=0)%Z.
Proof.
 intro E. pose proof (proj1 (proj1 H)) as R. split;[exact (proj1 R)|]. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). specialize (A E). destruct forms as (_ & T & S0).
 unfold lin3xe3_num.overrun. destruct (lin3exi_bottom.size_facts P (proj1 R)) as (w & _ & _ & _ & _ & _ & Sx). rewrite Sx,p4_eq. lia.
Qed.
Lemma low_band : (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Proof. exact (lin3zg_row.low_band d r x i core (proj1 band)). Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof. exact (lin3zg_row.drop_nums d r x i core (proj1 band)). Qed.
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=leanFront x /\ lin3xz1_read1.front1 a b=missF1 x.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _ & Ev & Ea & _). exact (lin3zg_row.slot_ok d r x i core A Ev Ea). Qed.
Theorem miss_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg (leanFront x) slot.
Proof.
 intros R0 R1. pose proof (proj1 (proj1 (proj1 H))) as Big. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & Hb & _). pose proof slot_ok as Sl. destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rs & Ff & _).
 exists (lin3xv4_read.growL P sa sb). split;[unfold lin3xv4_read.growL;destruct sa,sb;lia|]. split;[unfold lin3xv4_read.growL;destruct sa,sb;lia|]. intros q s Q Lm Ar.
 destruct (lin3xv4_read.read_lean P _ y G Big low_band Hb N3 N4 Gg mg sa sb q s R0 R1 Rs Q ltac:(lia) Ar) as (o & l & e & Run & M & D).
 exists o,l,e. rewrite <-Ff. exact (conj Run (conj M D)).
Qed.
(* the marks and the rest of the slot, as lin3xz1_read1.lean_one asks for them, floor P/2 *)
Lemma miss_fit : let K:=lin3e716_rear.fall d y in forall G,(p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z -> let g:=Z.to_N (Z.of_N G-4*(tollL P-y)-12) in
 lin3xx3_fit.floorOK P (P/2) /\ Forall (lin3xx3_fit.fitF P (P/2)) (lin3e525_tick.sixGap P::lin3xt2_read.tailGs P K y) /\ length (lin3xt2_read.tailGs P K y)=P-K+1 /\ (forall b,lin3exi_bottom.endRes b (lin3xt2_read.tailGs P K y)=2) /\
 lin3xx3_fit.fitF P (P/2) g /\ lin3e105_skel.rN g=lin3e105_skel.rN G.
Proof.
 intros K G Gg g. pose proof (proj1 (proj1 (proj1 H))) as Big. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & Hb & _). destruct drop_nums as (N3 & N4). fold K in N3,N4.
 destruct (lin3xt2_read.tail_ok P K y Big low_band Hb N3 N4) as (Fl0 & Ll & Lr). pose proof (p4_nonneg (P-10)) as N0.
 assert (Hl:(p4 (P/2)<=p4 (P-10))%Z) by (apply lin3x11_debris.p4_mono;pose proof (Nat.div_mod_eq P 2);lia).
 assert (Pu:(p4 P<=p4 (Pnx P))%Z) by (apply lin3x11_debris.p4_mono;unfold Pnx;lia).
 split;[exact (lin3xz1_drops.half_floor P ltac:(lia))|]. split;[|split;[exact Ll|split;[exact Lr|split]]].
 - constructor;[exact (lin3xx3_read.six_fit P (P/2) P (lin3xx3_fit.half_floor P ltac:(lia)) ltac:(pose proof (Nat.div_mod_eq P 2);lia) (le_n _))|]. eapply Forall_impl;[|exact Fl0]. intros h Hh. cbv beta in Hh. unfold lin3xx3_fit.fitF. lia.
 - unfold lin3xx3_fit.fitF,g. lia.
 - unfold g,lin3e105_skel.rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   replace (Z.of_N G-4*(tollL P-y)-12)%Z with (Z.of_N G+(-(tollL P-y)-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Theorem miss_one x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xz1_drops.f1Read x0 P mg (missF1 x) slot.
Proof.
 intros X01 R0 R1. pose proof (proj1 (proj1 (proj1 H))) as Big. pose proof H as (_ & (_ & D4 & _) & _). pose proof slot_ok as Sl. destruct drop_nums as (N3 & _). cbv zeta in N3. pose proof miss_fit as Ft.
 unfold lin3xv4_visit.leanSlot. cbv zeta in Ft|-*. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rs & _ & Ff). destruct (Ft G Gg) as (Fo & Fl & Ll & Lr & Rf & Rr).
 intros q s Q Lm Ar. rewrite <-Ff. destruct (lin3xz1_read1.lean_one x0 P _ X01 Fo _ y G mg sa sb q s Big D4 N3 Fl Ll Lr Rf Rr R0 R1 Rs Q Lm Ar) as (o & l & e & z & Run & M & (Z1 & Z2) & D).
 exists o,l,e,z. exact (conj Run (conj M (conj Z1 (conj Z2 D)))).
Qed.
Theorem miss_read1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg (missF1 x) slot.
Proof. intros R0 R1. exact (lin3xz1_walk.slotF1_of _ _ _ _ (miss_one 1 mg (le_n _) R0 R1)). Qed.
Lemma miss_tags : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) half_le marks). Qed.
Theorem miss_visit A R z c : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3xv4_visit.leanRow d r x (S x) R) (S x) [] dst.
Proof.
 intros Fl Wk St Rt. pose proof H as (_ & _ & _ & Rdy & _ & X12 & Q & _).
 exact (lin3xv4_visit.lean_visit A d r i x (S x) R z c Fl Wk ltac:(lia) Rdy Q band even_over ltac:(lia) St Rt).
Qed.
End Miss.
End lin3xz1_miss.

Module lin3xz4_row.
(* The lean law of an unpaid row up to its toll, the row as an argument.
   highDate d r x m i f : deck d, base r, date x, deadline m, level coefficient i, floor f: 867 X <= 100 price, price + 8 LpN f <= toll, date + 1 <
   deadline. high_row : visit, reading of the slot, reading of the row to m and to m + 1. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition highDate d r (x m i f:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x m /\ S x<m /\ 12<=x /\
 (dM d<y)%Z /\ (867*X<=100*y)%Z /\ (y+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z /\ lin3xx3_fit.floorOK P f /\
 0<wideMarker d r (m-1) /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Section Lean.
Variables (d:ldat) (r:Z) (x m i f:nat).
Hypothesis H : highDate d r x m i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma core : lin3zg_row.rowCore d r x i.
Proof.
 destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _). cbv zeta in A7,A8,A9. pose proof (lin3zg_row.forms _ A1) as (Fa & Ft & S0).
 pose proof (lin3e17_law.LpN_Z f) as Lh. assert (F0:(4<=4^Z.of_nat (S f))%Z) by (change 4%Z with (4^1)%Z at 1;apply Z.pow_le_mono_r;lia). assert (Y0:(0<=y)%Z) by lia. assert (Yt:(y<tollL P)%Z) by lia.
 exact (conj A1 (conj A2 (conj A3 (conj (fun _=>A4 ltac:(lia)) (conj A6 (conj A7 (conj Y0 Yt))))))).
Qed.
Local Notation forms := (lin3zg_row.forms _ (proj1 core)).
Lemma band : (AP P<y<tollL P)%Z.
Proof. pose proof core as C. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _). destruct forms as (Fa & _ & S0). split;[lia|unfold lin3zg_row.rowCore in C;tauto]. Qed.
Lemma even_over : (lin3xe3_num.overrun P y<=0)%Z.
Proof. exact (lin3zg_row.over_of d r x i core (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))))). Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof. exact (lin3zg_row.drop_nums d r x i core (proj1 band)). Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof. destruct H as (_ & _ & _ & _ & Jm & X). exact (lin3zg_row.layers d r x i core m Jm ltac:(tauto)). Qed.
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=lin3xv4_link.leanFront x.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _ & _ & _ & Ea & _). pose proof (lin3zg_row.slot_ok d r x i core (proj1 band) (fun _=>A) Ea) as S.
 destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct S as (A1 & A2 & A3 & _). exact (conj A1 (conj A2 A3)). Qed.
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Theorem slot_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg (lin3xv4_link.leanFront x) slot.
Proof.
 intros R0 R1. pose proof H as (R & _ & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs. pose proof slot_ok as Sl. destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & Ff). rewrite <-Ff.
 exact (lin3xz4_read.slot_leanF P f _ y G Fo Rs (proj1 Rs) A B N3 N4 Gg mg sa sb R0 R1 Rd).
Qed.
Lemma row_ok : lin3h97_row.rowOK d r (S x).
Proof.
 pose proof H as (_ & Pl & _ & Rd & Jm & X12 & _ & _ & _ & _ & _ & _ & Cl). destruct (Rd ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 pose proof (proj1 (proj1 (proj1 H))) as Big. destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He). split;[lia|exact (conj Li (conj Hp (conj Hm He)))].
Qed.
(* The row, from its own numbers only: the visit; the slot's reading; the reading of the row to its deadline; to a deadline raised by one with the marker spent *)
Theorem high_row :
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) m A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
   exists dst,c -[lin3r_rules.tm]->* dst /\ A (lin3e766_roll.afterPasses d r (S x) (x/2) m (slot R)) m [] dst) /\
 (forall mg,rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg (lin3xv4_link.leanFront x) slot) /\
 (forall mg fr lo hi,rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
   lin3xv4_link.walkB mg P (fr,3) (lin3xv4_link.leanFront x,3) lo hi (rowGrow d r x m) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) m (slot T))) /\
 (lin3exv_edge.spentMark d r m -> 1<wideMarker d r (m-1) -> lin3e716_turn.digitOK d r m -> forall mg fr lo hi,rOK mg -> rOK (mg+1) -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S m)+4<=limit P ->
   lin3xv4_link.walkB mg P (fr,3) (lin3xv4_link.leanFront x,3) lo hi (rowGrow d r x (S m)) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S m) (slot T))).
Proof.
 pose proof H as (R & Pl & _ & Rdy & Jm & X12 & Q & _ & _ & _ & Last & _ & Cl). pose proof (proj1 (proj1 R)) as Big. destruct (Rdy ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 split;[|split;[exact slot_read|split]].
 - intros A S z c Fl Wk St Rt. exact (lin3xv4_visit.lean_visit A d r i x m S z c Fl Wk ltac:(lia) Rdy Q band (fun _=>conj Big even_over) ltac:(lia) St Rt).
 - intros mg fr lo hi R0 R1 Lo Hi. exact (lin3xy4_walk.saved_gen d r x m Big Pl row_ok Jm Last layers slot _ mg fr lo hi (slot_read mg R0 R1) R0 R1 Lo Hi).
 - intros Sp Two Dg mg fr lo hi R0 R1 Nf Lo Hi.
   assert (T0:(0<=tollL P)%Z) by (destruct forms as (_ & T & S0);lia).
   exact (lin3xx7_law.gone_gen d r x m Big Pl Rp Li X12 Jm Cl layers Sp Two Dg T0 slot _ mg fr lo hi (slot_read mg R0 R1) R0 R1 Nf Lo Hi).
Qed.
End Lean.
End lin3xz4_row.

Module lin3xz1_far.
(* The missed row one short of its deadline, priced from 8.67 X to 8 LpN f under the toll, any row.
   farDate d r x i f : lin3xz4_row.highDate at the deadline S x, without S x < m and without marker 0 before the deadline; f any floor
   (lin3xx3_fit.floorOK). far_read (from FE or KV), far_one (from F1, either register), far_read1, far_visit: as in lin3xz1_miss. *)
Import lin3e17_val lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step
 lin3e718_object lin3f23_read lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound
 lin3e717_paid lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link
 lin3f27_fold lin3h97_scan lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie
 lin3v11_tierows lin3v13_link lin3x92_scan.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition farDate d r (x i f:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ x<S x /\ 12<=x /\
 (dM d<y)%Z /\ (867*X<=100*y)%Z /\ (y+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z /\ lin3xx3_fit.floorOK P f /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Section Far.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : farDate d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma core : lin3zg_row.rowCore d r x i.
Proof.
 destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _). cbv zeta in A7,A8,A9. pose proof (lin3zg_row.forms _ A1) as (Fa & Ft & S0).
 pose proof (lin3e17_law.LpN_Z f) as Lh. assert (F0:(4<=4^Z.of_nat (S f))%Z) by (change 4%Z with (4^1)%Z at 1;apply Z.pow_le_mono_r;lia). assert (Y0:(0<=y)%Z) by lia. assert (Yt:(y<tollL P)%Z) by lia.
 exact (conj A1 (conj A2 (conj A3 (conj (fun _=>A4 ltac:(lia)) (conj A6 (conj A7 (conj Y0 Yt))))))).
Qed.
Local Notation half_le := (lin3zg_row.half_le x).
Local Notation forms := (lin3zg_row.forms _ (proj1 core)).
Local Notation marks := (lin3zg_row.marks d r x i core).
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Lemma band : (AP P<y<tollL P)%Z.
Proof. pose proof core as C. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _). destruct forms as (Fa & _ & S0). split;[lia|unfold lin3zg_row.rowCore in C;tauto]. Qed.
Lemma even_over : (lin3xe3_num.overrun P y<=0)%Z.
Proof. exact (lin3zg_row.over_of d r x i core (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))))). Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof. exact (lin3zg_row.drop_nums d r x i core (proj1 band)). Qed.
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=lin3xv4_link.leanFront x /\ lin3xz1_read1.front1 a b=lin3xz1_miss.missF1 x.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _ & _ & Ea & _). exact (lin3zg_row.slot_ok d r x i core (proj1 band) (fun _=>A) Ea). Qed.
Theorem far_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg (lin3xv4_link.leanFront x) slot.
Proof.
 intros R0 R1. pose proof H as (R & _ & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs. pose proof slot_ok as Sl. destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & Ff & _). rewrite <-Ff.
 exact (lin3xz4_read.slot_leanF P f _ y G Fo Rs (proj1 Rs) A B N3 N4 Gg mg sa sb R0 R1 Rd).
Qed.
Theorem far_one x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xz1_drops.f1Read x0 P mg (lin3xz1_miss.missF1 x) slot.
Proof.
 intros X01 R0 R1. pose proof H as (R & (_ & D4 & _) & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big. pose proof slot_ok as Sl. destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & _ & Ff).
 destruct (lin3xz4_read.tail_ok P f _ y G Fo Rs Big A B N3 N4) as (Fl & Ll & Lr). pose proof (lin3xz4_read.rest_low P f _ y G Fo Big N3 Gg) as Rf. pose proof (lin3xz4_read.rest_res P f _ y G Big N3 Gg) as Rr.
 intros q s Q Lm Ar. rewrite <-Ff. destruct (lin3xz1_read1.lean_one x0 P f X01 Fo _ y G mg sa sb q s Big D4 N3 Fl Ll Lr Rf Rr R0 R1 Rd Q Lm Ar) as (o & l & e & z & Run & M & (Z1 & Z2) & D).
 exists o,l,e,z. exact (conj Run (conj M (conj Z1 (conj Z2 D)))).
Qed.
Theorem far_read1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg (lin3xz1_miss.missF1 x) slot.
Proof. intros R0 R1. exact (lin3xz1_walk.slotF1_of _ _ _ _ (far_one 1 mg (le_n _) R0 R1)). Qed.
Lemma far_tags : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) half_le marks). Qed.
Theorem far_visit A R z c : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[lin3r_rules.tm]->* dst /\ A (lin3xv4_visit.leanRow d r x (S x) R) (S x) [] dst.
Proof.
 intros Fl Wk St Rt. pose proof H as (R0 & _ & _ & Rdy & _ & X12 & Q & _).
 exact (lin3xv4_visit.lean_visit A d r i x (S x) R z c Fl Wk ltac:(lia) Rdy Q band (fun _=>conj (proj1 (proj1 R0)) even_over) ltac:(lia) St Rt).
Qed.
End Far.
End lin3xz1_far.

Module lin3xz4_law.
(* The instance of lin3xz4_row for the rows rD k j (pinch, fold, child), j + 5 <= k.
     law_high : 867 X <= 100 price, price < toll, date + 1 < deadline  ->  a lin3xx7_law.LawF with the lean slot and lin3xv4_link.leanFront, both parities.  The distance to the toll is lin3xz4_num.row_under.
   The line's rows are another family: they need their own instance of lin3xz4_row.high_row. *)
(* what every date of the row needs; no bound on the date *)
(* The instance: row j of level k (pinch, fold, child: decks rD k j), j + 5 <= k, any parity of the date *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind
 lin3xv6_link lin3e774_residue lin3xu2_core lin3xu2_seed.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation rowDate := lin3xy4_law.rowDate.
Local Opaque tollL valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Theorem high_date k j m' : 6<=k -> j+5<=k -> S (rU k j)<rM k j -> rM k j<=m' -> 0<wideMarker (rD k j) (rR k j) (m'-1) ->
 (867*4^Z.of_nat (dP (rD k j))<=100*price k j)%Z -> (price k j<tollL (dP (rD k j)))%Z -> lin3xz4_row.highDate (rD k j) (rR k j) (rU k j) m' (S j) (lin3xz4_num.fr k j).
Proof.
 intros K J5 Jm Lm L1 Lo Hi. assert (J:j+4<=k) by lia. pose proof (lin3xy4_law.floor_of k j K J5) as Bg.
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 unfold lin3xz4_row.highDate. cbv zeta. change (rowPrice (rD k j) (rR k j) (rU k j)) with (price k j).
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact (lin3xu0_row.row_ready k j K J ltac:(lia))|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[exact Lo|]. split;[exact (lin3xz4_num.row_under k j K J5 Hi)|]. split;[exact (lin3xz4_num.row_floor k j K J5)|].
 split;[exact L1|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|exact (lin3xy4_law.clear_of k j K J5 (S (rU k j)) ltac:(lia))].
Qed.
Theorem law_high k j : 6<=k -> j+5<=k -> rowDate k j (rM k j) -> (867*4^Z.of_nat (dP (rD k j))<=100*price k j)%Z -> (price k j<tollL (dP (rD k j)))%Z ->
 LawF k j (lin3xv4_visit.leanSlot (rD k j) (price k j) (lin3e729_caller.returnFields (rD k j) (rR k j) (rU k j))) (lin3xv4_link.leanFront (rU k j)).
Proof.
 intros K J5 (Jm & _ & Last) Lo Hi. assert (J:j+4<=k) by lia. pose proof (lin3xy4_law.floor_of k j K J5) as Bg. destruct (rok j) as (R0 & R1).
 pose proof (high_date k j (rM k j) K J5 Jm (le_n _) Last Lo Hi) as H. pose proof (lin3xz4_row.band _ _ _ _ _ _ H) as Bd. destruct (lin3xz4_row.high_row _ _ _ _ _ _ H) as (Vs & _ & Wk & Gn).
 split;[exact Jm|]. split;[lia|]. split;[exact Hi|]. split;[exact Vs|]. intros b fr lo hi Rs Q1 Q2.
 destruct b;[|exact (Wk _ fr lo hi R0 R1 Q1 Q2)]. destruct (Rs eq_refl) as ([Zr|Sp] & Nf).
 - assert (L1:0<wideMarker (rD k j) (rR k j) (S (rM k j)-1)) by (replace (S (rM k j)-1) with (rM k j) by lia;exact (saved_pos k j (rM k j) K J ltac:(lia) Zr)).
   destruct (lin3xz4_row.high_row _ _ _ _ _ _ (high_date k j (S (rM k j)) K J5 Jm ltac:(lia) L1 Lo Hi)) as (_ & _ & Wk1 & _). exact (Wk1 _ fr lo hi R0 R1 Q1 Q2).
 - exact (Gn Sp (lin3xy0_row.two_before k j K J ltac:(lia) Sp) (lin3xy0_row.digits_at k j K J ltac:(lia) (proj1 Bd)) _ fr lo hi R0 R1 Nf Q1 Q2).
Qed.
End lin3xz4_law.
