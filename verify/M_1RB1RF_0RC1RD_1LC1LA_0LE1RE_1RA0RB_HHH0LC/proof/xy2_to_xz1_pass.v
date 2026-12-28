(* 18 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e122_to_i44_rear e131_to_f79_base e134_to_i06_rear
 e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e556_to_i44_tape e573_to_e601_four e623_to_w03_size e702_to_xd9_head
 e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone e768_to_ya5_kstop e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e9_to_e16_pi ex1_to_ya1_cond
 ex4_to_xp0_read exi_to_xt2_walk exi_to_xx3_fit exv_to_exv_dates exv_to_zg_exit f10_to_f10_stage f57_to_xw7_clock f80_to_xv9_deep h95_to_xx3_read
 xb1_to_xy3_scan xe2_to_xy4_adic xw4_to_xw4_even xx3_to_yb1_mslot xy4_to_xz6_num.
From L3 Require lin3xy2_tape lin3xy4_cell lin3xz3_band.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xz1_band.
(* The even band AP .. 8.67 X, the row one short of its deadline: lin3xz3_band.bandRow, any row, any floor f.
   deep_slot1 : a strip past AP from the front F1, either register x0 (two trains: lin3xz1_read1.two_trains1); band_one : bandSlot from F1 has the exit
   front of lin3xz3_band.band_reads. *)
Module Strip.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e41_tow lin3e714_train lin3e35_hcr lin3xv7_num lin3e774_residue lin3xu2_core lin3xu2_row
 lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4.
Section Deep.
Variables (x0 P f h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i+f<=P)%nat.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
Theorem deep_read1 mg g r y s : r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xw4_num.roomFor P i x g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3e714_reserve.margin mg (p4 P) lin3e93_sweep.K1 (1-x0) y 3 s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros R4 Gu Rm R0 R1 Y Lim Fr. pose proof (lin3xz3_deep.deep_facts P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as Fa. pose proof (proj1 Rg) as Big.
 unfold highBack. unfold lin3xw4_num.roomFor in Rm. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P (S i) n T g r ltac:(clear - Big;lia) ltac:(clear - H2 J;lia) N R4 Gu (proj1 Cb) Rm) as Rs. subst q.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (P-S i+(P-n)+n+3) with (S (2*P+2-S i)) by (clear - Big H2 J N;lia).
 exact (lin3xz1_drops.read_drops1 x0 mg P f m0 ms (2*P+2-S i) _ _ r y s Big Fo ltac:(exact (lin3xz1_drops.rung_up P (S i) g n T ltac:(clear - H2 J;lia) N ltac:(clear - Big;lia) Gu (proj1 Cb))) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(clear;lia));(clear - Big H H2 J;lia)) ltac:(rewrite Lm;(clear - Big H2 J;lia)) Rs Y Lim Fr).
Qed.
Theorem deep_slot1 mg g b : x0<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xw4_read.deepRead P i x g b -> lin3xu3_core.f1Read x0 P mg (lin3xw4_read.frontD b) (fun R=>highBack P i x g (runsB P b R)).
Proof.
 intros X01 R0 R1 (Gu & Rd). apply (lin3xz1_drops.tail_slot1 x0 P mg b (highBack P i x g) (proj1 Rg) X01 M4 Ch R1);[|destruct b;[exact (proj2 Rd)|exact Logic.I]]. intros y s Y Lim Fr.
 destruct b as [gf|];[exact (deep_read1 mg g 1 y s ltac:(lia) Gu (proj1 Rd) R0 R1 Y Lim Fr)|exact (deep_read1 mg g 3 y s ltac:(lia) Gu Rd R0 R1 Y Lim Fr)].
Qed.
End Deep.
End Strip.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3f10_guard lin3f27_link lin3e93_sweep lin3e714_train lin3i03_meter.
Local Notation scale := lin3e774_residue.scale.
Local Opaque p4.
Section Band.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : lin3xz3_band.bandRow d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slotB back := (lin3xw4_visit.deepSlot back d y (lin3e729_caller.returnFields d r x)).
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation f1Read := lin3xu3_core.f1Read.
Lemma strip_one x0 n mg : x0<=1 -> S n+f<=P -> lin3xu2_core.onStrip P (S n) y -> rOK mg -> rOK (mg+1) -> f1Read x0 P mg (lin3xw4_link.deepFront x) (slotB (fun P=>lin3xu2_row.highBack P n)).
Proof.
 intros X01 Nf On R0 R1. destruct (lin3xz3_band.strip_fee d r x i f H n Nf On) as (js & g & b & F & Dr & Ff). pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _).
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
 exact (Strip.deep_slot1 x0 P f (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) (lin3xz3_band.row_mod d r x i f H) H2 ltac:(lia) Nf (proj1 (lin3xz3_band.adic d r x i f H)) W (lin3xz3_band.high_slot d r x i f H) On mg g b X01 R0 R1 Dr).
Qed.
Lemma train_one x0 mg : x0<=1 -> (512*scale P<15*chargeAt P y)%Z -> rOK mg -> rOK (mg+1) -> f1Read x0 P mg (lin3xw4_link.trainFront x) (slotB (fun P0=>lin3xu2_row.leanBack P0 (P0-f-1))).
Proof.
 intros X01 Hi R0 R1. destruct (lin3xz3_band.train_fee d r x i f H) as (js & g & b & F & Fg & Se & Em). pose proof (lin3xz3_band.fall_nums d r x i f H Hi) as Nm.
 pose proof (proj1 H) as RA. pose proof (proj1 (proj2 RA)) as Ch. pose proof (proj1 (lin3xz3_band.adic d r x i f H)) as Fo. pose proof (proj1 (proj1 RA)) as Big. destruct (lin3xz3_band.half_f d r x i f H) as (F2 & F1).
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 destruct (lin3xx3_fall.fall_shape P f y Fo Big Nm) as (g0 & gs & q0 & n & r0 & Fit & Le & Jb & Nb & Sum & Rf & Sh).
 pose proof (fun q s=>lin3xz1_read1.two_trains1 x0 P f X01 Fo q0 n g0 gs r0 g mg q s Fit Le Jb Nb Sum (proj1 Rf) (proj2 Rf) Fg R0 R1) as Rd.
 unfold lin3xw4_link.trainFront. intros q s Q1 Q2 Fr. destruct (Rd q s Q1 ltac:(lia) Fr) as (o & l & e & Run & Mg & D). destruct b as [gf|];rewrite <-Em.
 - destruct Se as (Rm1 & Pb & Rb3). rewrite Rm1 in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   destruct (lin3ya4_miss1.older_word x0 P X01 gf (mg+1) (q+2*P+8-x0) e Ch Pb Rb3 R1 ltac:(unfold Pnx in Q1;lia) ltac:(unfold lin3e723_train.wideEnough;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2,(q+2*P+8-x0+(2*P+3+x0)). split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run Run2)|]. split;[clear -M2;destruct x0;exact M2|]. split;[lia|]. split;[lia|]. intro Y. rewrite Sh,D,D2. reflexivity.
 - rewrite Se in Mg. exists o,l,e,(q+2*P+8-x0). split;[exact Run|]. split;[clear -Mg X01;destruct x0 as [|[|x1]];[exact Mg|exact Mg|exfalso;lia]|]. split;[lia|]. split;[lia|]. intro Y;rewrite Sh;exact (D Y).
Qed.
Theorem band_one x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> f1Read x0 P mg (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x).
Proof.
 intros X01 R0 R1. unfold lin3xz3_band.bandFront. destruct (lin3xz3_band.lowSide P y) eqn:Sd;pose proof Sd as Sd';unfold lin3xz3_band.lowSide in Sd'.
 - apply Z.leb_le in Sd'. destruct (lin3xz3_band.strip_at d r x i f H Sd') as (Nf & On). exact (lin3xu3_core.read_as _ _ _ _ _ _ _ _ _ (lin3xz3_band.low_tape d r x f Sd) (strip_one x0 _ mg X01 Nf On R0 R1)).
 - apply Z.leb_gt in Sd'. exact (lin3xu3_core.read_as _ _ _ _ _ _ _ _ _ (lin3xz3_band.high_tape d r x f Sd) (train_one x0 mg X01 Sd' R0 R1)).
Qed.
End Band.
End lin3xz1_band.

Module lin3xz4_read.
(* The lean rear of a row read with the floor f (lin3xx3_fit.floorOK), for x + 8 LpN f <= toll and 867 X <= 100 x. The markers of the lean train come
   from lin3xx3_fall.lead_fit. Any slot fields (a, b). slot_leanF : read by either register (lin3xu3_core.eRead). *)
Import lin3e20_zone lin3e105_skel lin3e227_upper lin3e525_tick lin3e93_sweep lin3f10_guard lin3f27_link.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque p4.
Section Read.
Variables (P f K:nat) (x:Z) (G:N).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg0 : lin3e38_sz.RegSz P.
Hypothesis Big : 976<=P.
Hypothesis Hi : (867*4^Z.of_nat P<=100*x)%Z.
Hypothesis HiF : (x+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation tailGs := (lin3xt2_read.tailGs P K x).
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Hypothesis Gg0 : (p4 (P-10)<=Z.of_N G-4*D-12<=64*p4 (Pnx P))%Z.
(* the marks and the rest, as lin3xz1_read1.lean_one asks for them *)
Lemma lean_fit : Forall (fun h=>(p4 f<=Z.of_N h<=64*p4 (Pnx P))%Z) (sixGap P::tailGs) /\ length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2) /\ (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z /\ rN g=rN G.
Proof.
 pose proof (lin3xx4_read.rest_low P f x Fo Big G Gg0) as Gf. pose proof (p4_nonneg f) as N0. destruct (lin3xt2_read.tail_shape P K x Big KP) as (Ll & Lr).
 split;[exact (proj1 (lin3xx3_fall.lead_fit P f K x Fo Rg0 Hi HiF KP Dk))|]. split;[exact Ll|]. split;[exact Lr|]. split;[rewrite Z2N.id;lia|]. exact (lin3xv4_read.rest_res P x G (p4 f) N0 (proj1 Gf)).
Qed.
Theorem slot_leanF x0 mg a b : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b ->
 lin3xu3_core.eRead x0 P mg (lin3xv4_read.frontL b) (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)).
Proof.
 intros X01 R0 R1 W. apply (lin3xu3_core.exact_read _ x0 (lin3xv4_read.growH x0 P a b));[unfold lin3xv4_read.growH;destruct a,b;lia|].
 intros y s Y Lim Fr. exact (lin3xx4_read.read_leanF P f K x Fo Rg0 Big Hi HiF KP Dk x0 G X01 Gg0 mg a b y s R0 R1 W Y ltac:(lia) Fr).
Qed.
End Read.
End lin3xz4_read.

Module lin3zg_deck.
(* An untied row priced between AP and the toll, on any deck: one theorem for the rows of pinch, fold, line and child.
   deckBase d r u i : what is asked of the deck d, base r, date u;   deckTop d r u f : the same floor f for the even band and for prices from 8.67 X on.
   nearReads  : a slot read by either register (head digit x0), exit f from FE and FV, f1 from F1.   over_slot : the row's turn leaves such a slot.
   rowGiven gives a visit to any deadline, including the last call on the line.
   slotGiven : such a slot with its readings.   Prices up to AP: lin3zg_free. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e227_upper lin3e573_order lin3e570_row lin3e659_bound lin3e93_sweep lin3xy2_tape.
Local Notation AP := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation spentMark := lin3exv_edge.spentMark.
Record deckBase d r (u i:nat) : Prop := {
 k_reg : lin3e42_fast.RegA (dP d); k_plain : lin3e725_tag.plainRow d r; k_kap : (0<=dkap d)%Z; k_ready : lin3e729_row.readyRow d r i u (S u); k_date : 13<=u; k_money : (dM d<rowPrice d r u)%Z;
 k_fund : forall a,a<u -> rowFund d r a; k_clear : lin3f56_lean.clearOK d r (S u);
 k_scale : 2<=dh d /\ 3*dh d+4<=dP d; k_wind : lin3xu2_seed.windowed (dP d) (dh d) (rowPrice d r u) }.
Definition deckTop d r (u f:nat) : Prop := dh d<f /\ lin3xz3_num.adicAt (dP d) f (rowPrice d r u).
Lemma k_early d r u i (H:deckBase d r u i) a : 1<=a<u ->
 lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Proof. exact (lin3i12_fee.basic_early _ _ _ _ (k_plain _ _ _ _ H) (k_fund _ _ _ _ H)). Qed.
Lemma base_pos d r u i : deckBase d r u i -> (0<=rowPrice d r u)%Z.
Proof.
 intro H. pose proof (proj1 (k_ready _ _ _ _ H (Nat.lt_succ_diag_r u))) as V. pose proof (Nat.Div0.mul_div_le u 2) as A.
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r u (u/2) V ltac:(lia))).
Qed.
Definition nearReads P S0 f f1 : Prop := forall mg,rOK mg -> rOK (mg+1) -> forall x0,x0<=1 -> lin3xu3_core.eRead x0 P mg f S0 /\ lin3xu3_core.f1Read x0 P mg f1 S0.
Definition rowGiven d r (u:nat) (S0:list run->list run) : Prop := let P:=dP d in
 (forall m A R z c,u<m -> lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] ->
   exists dst,c -[tm]->* dst /\ A (afterPasses d r (S u) (u/2) m (S0 R)) m [] dst).
(* a slot with its turn and its readings, and what the row is worth by it *)
Definition slotGiven d r (u:nat) : Prop := exists S0 f f1,rowGiven d r u S0 /\ nearReads (dP d) S0 f f1.
Section Row.
Variables (d:ldat) (r:Z) (u i:nat).
Hypothesis H : deckBase d r u i.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Hypothesis Tl : (y<tollL P)%Z.
Let Rd := k_ready _ _ _ _ H.
Let Y0 := base_pos _ _ _ _ H.
Let U13 := k_date _ _ _ _ H.
Lemma core : lin3zg_row.rowCore d r u i.
Proof. exact (conj (k_reg _ _ _ _ H) (conj (k_plain _ _ _ _ H) (conj (k_kap _ _ _ _ H) (conj Rd (conj (Nat.le_trans 12 13 _ ltac:(lia) U13) (conj (k_money _ _ _ _
 H) (conj Y0 Tl))))))). Qed.
Let Big : 976<=P := proj1 (proj1 (k_reg _ _ _ _ H)).
Theorem row_tags : lin3e725_tag.pricesFit d r (S u) (u/2).
Proof. exact (lin3e725_tag.tags_before d r u (u/2) (k_plain _ _ _ _ H) (lin3zg_row.half_le u) (lin3zg_row.marks d r u i core)). Qed.
(* Replacing a slot consumes its first turn. From the next date
   onward the same row argument applies to both heads. *)
Theorem slot_read S0 f f1 m c b fr : nearReads P S0 f f1 -> u<m ->
 0<wideMarker d r (m-1) ->
 (b=true -> ((valueAt d r m 0<=AP P)%Z \/ spentMark d r m) /\ fr<>FV) ->
 lin3xy0_link.rowRead d r u m (S u) c b S0 f f1 fr.
Proof.
 intros Read L Last Raised.
 apply (lin3xy0_link.read_slot d r u m (S u) c b S0 f f1 fr (4*P+13) (4*P+13)
   ltac:(lia) ltac:(lia) ltac:(lia) L row_tags).
 - intros _. split.
   + pose proof (k_plain _ _ _ _ H) as Pl. pose proof (k_clear _ _ _ _ H) as Cl.
     destruct (Rd (Nat.lt_succ_diag_r u)) as (_ & El & Rp & _ & Li & _).
     refine (conj (k_reg _ _ _ _ H) (conj Pl (conj Rp (conj Li (conj Cl _))))).
     exists i. exact (conj El (lin3zg_row.keep_x d r u i core)).
   + destruct b;[|left;exact Last]. destruct (Raised eq_refl) as ([Sv|Sp] & Nf).
     * left. cbn [lin3xy0_link.deadline]. replace (S m-1) with m by lia.
       exact (lin3f68_mark.marker_pos d r m ltac:(apply Nat.div_str_pos;lia) Sv).
     * right. exact (conj eq_refl (conj Nf Sp)).
 - unfold lin3xy0_link.credit. replace (S u-u) with 1 by lia. lia.
 - unfold lin3xy0_link.credit. replace (S u-u) with 1 by lia. lia.
 - intros mg R0 R1. exact (Read mg R0 R1 (lin3f80_f55_rows.head c)
     ltac:(destruct c;cbn [lin3f80_f55_rows.head];lia)).
Qed.
Lemma slot_raise m T : u<m ->
 lin3e672_lean.walks P (rowIn d r m) [] (afterPasses d r (S u) (u/2) m T) []
   (afterPasses d r (S u) (u/2) (S m) T).
Proof.
 intro L. destruct (Rd (Nat.lt_succ_diag_r u)) as (V & _ & Rp & _ & Li & _).
 apply (lin3e771_walk.next_pass d r (S u) (u/2) m T V Rp Li L).
 - destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r u) (u/2)) as [A|A].
   + exfalso. exact (proj1 (Z.lt_nge _ _) Tl (proj1 (lin3e695_edge.first_iff d r u V Rp) (or_introl A))).
   + replace (u/2) with (wideMarker d r u) by lia. exact Good.
 - exact (lin3zg_row.keep_x d r u i core).
Qed.

Theorem slot_row S0 : turnsTo d r u S0 -> rowGiven d r u S0.
Proof.
 intros Turn m A R z c Um Fl Wk St Rt.
 destruct (Rd (Nat.lt_succ_diag_r u)) as (V & _ & Rp & _ & Li & _).
 pose proof (lin3zg_row.keep_x d r u i core) as Keep.
 destruct (returnFields d r u) as [[[j G] a] b] eqn:F.
 destruct (Turn R z j G a b Rt F) as (w & Y & Act & Kept).
 destruct Rt as (Pres & View & Tail).
 pose proof (lin3e732_parent.clock_keep d r u z R Pres) as Old.
 rewrite View,F,Tail in Old. change (runsZ (Pnx P) [] R) with R in Old.
 assert (Eq:runsZ P z R=runsZ P [(lin3e594_prefix.passGaps d r u (u/2)++[G],a,b)] R).
 { rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 destruct (Wk _ _ _ _ _ _ Um (Fl _ _ _ _ _ _ St Eq) Act) as (mid & Path & Next).
 destruct (lin3e716_iter.run_kept A d r (S u) (u/2) Y w mid _ m (m-S u)
   Fl Wk V Rp Li Keep Next Kept ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia. exists dst.
 split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Fl _ _ _ _ _ [] End (proj2 I)).
Qed.
Theorem given S0 f f1 : turnsTo d r u S0 -> nearReads P S0 f f1 -> slotGiven d r u.
Proof. intros Tn Re. exists S0,f,f1. exact (conj (slot_row S0 Tn) Re). Qed.
(* ---- the leaning slot: an odd date, or a price from 8.67 X on *)
Variable fb : nat.
Hypothesis Top : deckTop d r u fb.
Hypothesis Mi : (AP P<y)%Z.
Section Lean.
Hypothesis Ev : u mod 2=0 -> (867*X<=100*y)%Z.
Local Notation leanS := (lin3xv4_visit.leanSlot d y (returnFields d r u)).
Definition missF1 (x:nat) : lin3f27_link.front := match x mod 4 with 1 => FE | 2 => FV | _ => F1 end.
Lemma lean_turn : turnsTo d r u leanS.
Proof.
 destruct (Rd (Nat.lt_succ_diag_r u)) as (V & L & Rp & Du & Li & Mk). intros T z j G a b Rt EF. rewrite EF. pose proof Rt as (Pres & View & Tail). rewrite EF in View. pose proof (lin3e732_parent.clock_keep d r u z T Pres) as Old.
 assert (Room:lin3xv4_visit.lean_room P y G).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|O].
   - right. split;[|exact (conj Big (lin3zg_row.over_of d r u i core (Ev E)))]. destruct (lin3xw4_visit.even_slot d r u ltac:(lia) E) as (js & g & b' & E'). rewrite E' in EF. injection EF as _ <- _ _. reflexivity.
   - left. assert (O1:u mod 2=1) by (pose proof (Nat.mod_upper_bound u 2 ltac:(lia));lia).
     destruct (lin3e766_view.odd_base d r u ltac:(lia) O1) as (j1 & G1 & b1 & E1). rewrite E1 in EF. injection EF as _ _ <- _. destruct (lin3e766_turn.spare_room _ _ _ _ _ _ _ V Pres View) as [Mn Rm]. split;[exact Mn|lia]. }
 exact (lin3xv4_visit.lean_turn d r u j G a b T V Rp Du Li Mk (proj1 Old) Room (conj Mi Tl)).
Qed.
(* the marks and the rest of the slot, as lin3xz1_read1.lean_one asks for them: floor P/2 up to 10.66 X *)
Lemma low_fit : (100*y<=1066*X)%Z -> let K:=lin3e716_rear.fall d y in forall G,(p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z -> let g:=Z.to_N (Z.of_N G-4*(tollL P-y)-12) in
 Forall (lin3xx3_fit.fitF P (P/2)) (lin3e525_tick.sixGap P::lin3xt2_read.tailGs P K y) /\ length (lin3xt2_read.tailGs P K y)=P-K+1 /\ (forall b,lin3exi_bottom.endRes b (lin3xt2_read.tailGs P K y)=2) /\
 lin3xx3_fit.fitF P (P/2) g /\ lin3e105_skel.rN g=lin3e105_skel.rN G.
Proof.
 intros Hb K G Gg g. destruct (lin3zg_row.drop_nums d r u i core Mi) as (N3 & N4). fold K in N3,N4.
 destruct (lin3xt2_read.tail_ok P K y Big (lin3zg_row.low_band d r u i core Mi) Hb N3 N4) as (Fl0 & Ll & Lr). pose proof (lin3f27_link.p4_nonneg (P-10)) as N0.
 assert (Hl:(p4 (P/2)<=p4 (P-10))%Z) by (apply lin3x11_debris.p4_mono;pose proof (Nat.div_mod_eq P 2);lia).
 assert (Pu:(p4 P<=p4 (Pnx P))%Z) by (apply lin3x11_debris.p4_mono;unfold Pnx;lia).
 split;[|split;[exact Ll|split;[exact Lr|split]]].
 - constructor;[exact (lin3xx3_read.six_fit P (P/2) P (lin3xx3_fit.half_floor P ltac:(lia)) ltac:(pose proof (Nat.div_mod_eq P 2);lia) (le_n _))|]. eapply Forall_impl;[|exact Fl0]. intros h Hh. cbv beta in Hh. unfold lin3xx3_fit.fitF. lia.
 - unfold lin3xx3_fit.fitF,g. lia.
 - unfold g,lin3e105_skel.rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   replace (Z.of_N G-4*(tollL P-y)-12)%Z with (Z.of_N G+(-(tollL P-y)-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Theorem lean_reads : nearReads P leanS (lin3xv4_link.leanFront u) (missF1 u).
Proof.
 intros mg R0 R1 x0 X01. pose proof (proj1 (k_reg _ _ _ _ H)) as Rs. pose proof (proj1 (proj2 (k_plain _ _ _ _ H))) as D4.
 pose proof (lin3zg_row.slot_ok d r u i core Mi Ev (k_early _ _ _ _ H)) as Sl. destruct (lin3zg_row.drop_nums d r u i core Mi) as (N3 & N4). cbv zeta in N3,N4.
  pose proof low_fit as Lf.
 unfold lin3xv4_visit.leanSlot. cbv zeta in Lf|-*. destruct (returnFields d r u) as [[[j G] a] b]. destruct Sl as (Gg & Rs1 & Ff & F1f). unfold lin3xv4_link.leanFront,missF1. rewrite <-Ff,<-F1f.
 destruct (Z_le_gt_dec (100*y) (1066*X)) as [Hb|Hb].
 - destruct (Lf Hb G Gg) as (Fl & Ll & Lr & Rf & Rr). split;[exact (lin3xv4_read.slot_low P _ y Big (lin3zg_row.low_band d r u i core Mi) Hb N3 N4 G Gg x0 mg a b X01 R0 R1 Rs1)|].
   exact (lin3xz1_read1.lean_one x0 P _ X01 (lin3xz1_drops.half_floor P ltac:(lia)) _ y G mg a b Big D4 N3 Fl Ll Lr Rf Rr R0 R1 Rs1).
 - pose proof (proj2 Top) as Ad. pose proof (proj1 Ad) as Fo.
   pose proof (lin3xz3_num.toll_gap P fb y Ad _ (proj1 (proj2 (lin3zg_row.forms _ (k_reg _ _ _ _ H)))) Tl) as B.
   assert (A:(867*X<=100*y)%Z) by lia.
   destruct (lin3xz4_read.lean_fit P fb _ y G Fo Rs Big A B N3 N4 Gg) as (Fl & Ll & Lr & Rf & Rr).
   split;[exact (lin3xz4_read.slot_leanF P fb _ y G Fo Rs Big A B N3 N4 Gg x0 mg a b X01 R0 R1 Rs1)|exact (lin3xz1_read1.lean_one x0 P fb X01 Fo _ y G mg a b Big D4 N3 Fl Ll Lr Rf Rr R0 R1 Rs1)].
Qed.
End Lean.
(* ---- every price from AP to the toll *)
Theorem over_slot : slotGiven d r u.
Proof.
 destruct (Z_lt_ge_dec (100*y) (867*X)) as [B|B];[destruct (Nat.eq_dec (u mod 2) 0) as [E|O]|].
 - destruct (k_scale _ _ _ _ H) as (H2 & H3). destruct Top as (B1 & B2). destruct (Rd (Nat.lt_succ_diag_r u)) as (V & _ & Rp & _).
   assert (Bd:lin3xz3_band.bandRow d r u i fb) by exact (conj (k_reg _ _ _ _ H) (conj (k_plain _ _ _ _ H) (conj (k_kap _ _ _ _ H) (conj Rd (conj (Nat.le_trans 12
    13 _ ltac:(lia) U13) (conj (k_money _ _ _ _ H) (conj Mi (conj B
     (conj (conj E (conj H2 (conj B1 (conj (k_wind _ _ _ _ H) B2)))) (k_early _ _ _ _ H)))))))))).
   refine (given (lin3xz3_band.bandSlot fb d r u) (lin3xz3_band.bandFront P y u) (lin3xz3_band.bandFront P y u) _ _).
   + intros T z j G a b _ EF. unfold lin3xz3_band.bandSlot. destruct (lin3xz3_band.band_fee d r u i fb Bd) as (js & g & b' & F & Fee). rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
     exact (lin3xw4_visit.deep_turn d r u V Rp ltac:(lia) ltac:(lia) (lin3xz3_band.land d r u i fb Bd) _ js g b' T (lin3xz3_band.band_turn d r u i fb Bd) Fee).
   + intros mg R0 R1 x0 X01. exact (conj (lin3xz3_band.band_reads d r u i fb Bd x0 mg X01 R0 R1) (lin3xz1_band.band_one d r u i fb Bd x0 mg X01 R0 R1)).
 - exact (given _ _ _ (lean_turn (fun E=>False_ind _ (O E))) (lean_reads (fun E=>False_ind _ (O E)))).
 - exact (given _ _ _ (lean_turn (fun _=>Z.ge_le _ _ B)) (lean_reads (fun _=>Z.ge_le _ _ B))).
Qed.
End Row.
End lin3zg_deck.

Module lin3xz1_plain.
(* A plain date one before the end. When the date is odd, its one saved
   marker precedes a crossed slot. Both register heads see the same slot. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e714_train lin3e729_slots lin3i03_meter lin3f27_link lin3xu3_core lin3ze2_plain lin3v23_rowt.
Local Notation AP := lin3e9_unit.AP.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation lowFront := lin3xe2_row.lowFront.
Definition plainDate d r (x i:nat) : Prop := let y:=rowPrice d r x in
 lin3e42_fast.RegA (dP d) /\ lin3e725_tag.plainRow d r /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\ (y<=AP (dP d))%Z /\ (y<tollL (dP d))%Z /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition oddF1 (x:nat) : lin3f27_link.front := if x mod 4 =? 1 then FE else F1.
Section Plain.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : plainDate d r x i.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r x).
Lemma facts : 976<=P /\ P mod 4=0 /\ (2<=dlam d)%Z /\ lin3e664_prefix.viable d r /\ lin3e318_three.rapid d /\ lin3e695_drop.linedUp d /\ x/2<=x /\ (0<=y)%Z.
Proof.
 pose proof H as (R & Pl & Rd & X12 & _). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _). assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 split;[exact (proj1 (proj1 R))|]. split;[exact (proj1 (proj2 Pl))|]. split;[rewrite L;apply lin3e40_w4.lamT_ge|]. split;[exact V|]. split;[exact Rp|]. split;[exact Li|]. split;[exact Hx|].
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V Hx)).
Qed.
Lemma own_gap : taggedGap P (gapAt d r (S x) (x/2)).
Proof.
 destruct facts as (Big & D4 & _ & V & _ & _ & Hx & Y0). pose proof H as (R & Pl & _ & X12 & Cap & _).
 unfold gapAt. replace (S x-1) with x by lia. apply lin3e715_saved.tagged_price;[exact (proj1 R)|exact D4| |exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))].
 exact (conj Y0 Cap).
Qed.
(* ---- an odd date *)
Definition oddSlot (T:list run) : list run := trailRuns [gapAt d r (S x) (x/2)] (slotRuns P (crossOf d r x) T).
Section Odd.
Hypothesis Od : x mod 2=1.
Lemma odd_slot : readable P (crossOf d r x) /\
 botFront FE (crossOf d r x)=lowFront x /\ botFront4 F1 (crossOf d r x)=oddF1 x.
Proof.
 destruct facts as (Big & D4 & L2 & _ & _ & _ & _ & Y0). pose proof H as (R & Pl & _ & X12 & Cap & _ & Pay & _).
 unfold crossOf,lowFront,oddF1. destruct (lin3v18_slot.odd_phase x ltac:(lia) Od) as (j & [E|E]).
 - pose proof (lin3v18_slot.cross_none d r j R D4 L2 y ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as C. rewrite <-E in C.
   replace (x mod 4) with 1. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j) with (1+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   destruct (lin3e729_caller.returnFields d r x) as [[[n G] a] [g|]].
   + discriminate (proj2 C).
   + split;[exact C|split;reflexivity].
 - pose proof (lin3v18_slot.cross_word d r j R D4 L2 y ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as C. rewrite <-E in C.
   replace (x mod 4) with 3. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j+2) with (3+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   destruct (lin3e729_caller.returnFields d r x) as [[[n G] a] [g|]].
   + split;[exact C|split;reflexivity].
   + discriminate (proj2 C).
Qed.
Theorem odd_reads : lin3zg_deck.nearReads P oddSlot (lowFront x) (oddF1 x).
Proof.
 intros mg R R1 z Z1. destruct facts as (Big & D4 & _). destruct odd_slot as (Sl & <- & <-).
 pose proof (read_E z mg P _ Z1 R R1 ltac:(lia) Sl) as E.
 pose proof (read_F1 z mg P _ Z1 R R1 ltac:(lia) D4 Sl) as F.
 pose proof (Forall_cons _ own_gap (Forall_nil _)) as Tg.
 assert (Read:forall fr q a s, q<=a<=S q -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q ->
   q+(4*P+13)<=limit P -> at0 z mg P fr a s ->
   exists o l e w,StepM s o l e /\
    at0 z (mg+1) (Pnx P) (edgeF (botFront FE (crossOf d r x)) (botFront4 F1 (crossOf d r x)) fr) w e /\
    q<=w+1 /\ w<=q+(4*P+13) /\ forall T,den (oddSlot T) 0inf=o (den T 0inf)).
 { intros fr q a s A Lo Hi B. pose proof (gapAdj_le fr 1).
   destruct (prefix z mg P [gapAt d r (S x) (x/2)] 1 _ _ _ fr a s _ _
     ltac:(lia) ltac:(lia) eq_refl Tg E F R ltac:(unfold Pnx in Lo;lia)
     ltac:(lia) ltac:(lia) B) as (o & l & e & w & Run & At & W & Y & D).
   exists o,l,e,w. split;[exact Run|]. split;[exact At|]. split;[lia|]. split;[lia|exact D]. }
 split;intros q s Lo Hi A.
 - destruct A as [A|A];[exact (Read FE q q s ltac:(lia) Lo Hi A)|exact (Read FV q (S q) s ltac:(lia) Lo Hi A)].
 - exact (Read F1 q q s ltac:(lia) Lo Hi A).
Qed.
End Odd.
End Plain.
End lin3xz1_plain.

Module lin3xz1_spent.
(* At 2 mod 4 the spent visit leaves an older word. Its first arrival is
   always F1. From F1 itself the word exits at FV. *)
Import lin3e41_tow lin3e570_row lin3e767_fund lin3e729_slots lin3f27_link lin3ze2_plain lin3xu3_core.
Section Spent.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x i.
Local Notation P := (dP d).
Definition fields : lin3e257_budget.fields := lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x).
Theorem spent_reads : x mod 4=2 -> lin3zg_deck.nearReads P (slotRuns P fields) F1 FV.
Proof.
 intros M4 mg R0 R1 z Z1. pose proof H as (R & Pl & _ & X12 & _ & Tl & early & _).
 pose proof (lin3xz1_plain.facts d r x i H) as (Big & D4 & L2 & _).
 assert (Sl:readable P fields).
 { split;[exact (lin3xf4_slot.spent_even d r x Pl R L2 early X12 M4 Tl)|reflexivity]. }
 split.
 - exact (read_more _ z (3*P+9) (3*P+12) (4*P+13) (4*P+13) P mg _ _ ltac:(lia) ltac:(lia)
           (read_E z mg P fields Z1 R0 R1 ltac:(lia) Sl)).
 - exact (read_more _ z (3*P+9) (3*P+12) (4*P+13) (4*P+13) P mg _ _ ltac:(lia) ltac:(lia)
           (read_F1 z mg P fields Z1 R0 R1 ltac:(lia) D4 Sl)).
Qed.
End Spent.
End lin3xz1_spent.

Module lin3xz6_read.
(* A bare gap from K1 stays on K1. *)
Import lin3b2_rle lin3e20_zone lin3e93_sweep lin3e105_skel lin3e714_train lin3e714_reserve lin3e131_foldw lin3e136_foldv lin3f27_link lin3f10_guard
 lin3f23_read lin3i03_meter.
Local Opaque p4.
Lemma gap_read1 x0 mg P G y s : rOK mg -> rOK (mg+1) -> 512<=P -> rN G=3 ->
  (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y ->
  y+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) y 3 s ->
  exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (y+1) 3 e /\
    forall X, den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
  intros R0 R1 L G3 Gb Y Lim H. pose proof (lin3xx3_fit.half_floor P L) as Fo.
  pose proof (lin3xx3_fit.floor_le _ _ Fo).
  pose proof (lift_any mg (p4 P) (Pnx P) K1 (1-x0) y 3 s R0 (p4_nonneg P) ltac:(lia) H) as V.
  destruct (lin3xx3_fit.label_step K1 (1-x0) (mg+1) P (P/2) y 3 s G ltac:(discriminate) (proj1 R1)
    Fo ltac:(unfold Pnx in Y;lia) V ltac:(unfold lin3xx3_fit.fitF;lia)) as (a & E & M).
  do 2 eexists. exists a. split;[exact (vitemVM_ok s (VW (WM G)) a E)|].
  rewrite G3 in M. rewrite Nat.add_1_r. split;[exact M|]. intro T. reflexivity.
Qed.
End lin3xz6_read.

Module lin3xz6_carry.
(* At a 0 mod 4 carry the slot is just the initial gap of the next block.
   Both registers can read it, independently of the remaining turns. *)
Import lin3e41_tow lin3e20_zone lin3e93_sweep lin3e565_tail lin3e565_seed lin3e570_row lin3e570_slots lin3f27_link.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Opaque p4 rowPrice feeAt.
Section Carry.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x i.
Hypothesis M4 : x mod 4=0.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r x).
Local Notation t := (thirdDate (thirdLength x)).
Local Notation g := (feeAt d r t).
Local Notation gap := (lin3e768_pass.backGap P y g).
Hypothesis Ch : (15*lin3e772_index.chargeAt P y<=352*4^Z.of_nat P)%Z.
Lemma phase0 : x=t+3.
Proof. pose proof H as (_ & _ & _ & X12 & _). exact (lin3xi2_spent.date40 _ M4 X12). Qed.
Lemma gap_size : lin3e105_skel.rN gap=3 /\ (p4 P<=Z.of_N gap<=64*p4 (Pnx P))%Z.
Proof.
 pose proof H as (Rg & Pl & _ & X12 & _ & _ & Early & _). destruct (lin3xz1_plain.facts d r x i H) as (Big & D4 & _ & _ & _ & _ & Hx & Y0). pose proof phase0 as Ph.
 assert (Ym:(y mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 exact (lin3xv7_slot.edge_gap P _ _ y Rg D4 (Early (S t) ltac:(lia)) (Early (S (S t)) ltac:(lia)) Y0 Ym Ch).
Qed.
Theorem carry_reads x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xu3_core.eRead x0 P mg FE (trailRuns [gap]) /\ lin3xu3_core.f1Read x0 P mg F1 (trailRuns [gap]).
Proof.
 intros X01 R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). destruct gap_size as (Gr & Gb). split.
 - refine (lin3xu3_core.read_more _ _ _ _ _ _ _ _ _ _ _ _ (lin3xx3_fit.gap_reads x0 mg P gap R0 R1 ltac:(lia) Gr Gb));lia.
 - apply (lin3xu3_core.exact_read _ x0 1);[lia|]. intros q s Q Lim A. exact (lin3xz6_read.gap_read1 x0 mg P gap q s R0 R1 ltac:(lia) Gr Gb Q Lim A).
Qed.
End Carry.
End lin3xz6_carry.

Module lin3xz6_cell.
(* The collision cell of any row (d,r) on its strip: date u = 0 mod 4, 399.9 X < 15 A <= 472 X.
     apart d r u : the one number premise: the rest of the fee is in neither thin set (KE side lin3xw8b_num.thin7, K1 side lin3xz6_num.thinG);
     cell_apart  : apart from the ladder's sizes dlam = lamT (S j), dkap = kapT k (S j), dP = PL k (S (S j)) and k + j + 11 <= 2^(j+1) (S t - S t / 2),
      t the date of the fee (lin3xz3_adic.marked);
     cell_front  : the slot is read by F1 (by FE and KV: lin3xy4_cell.read_even).   The row: lin3zg_free.cell_slot. *)
Import lin3r_rules lin3e41_tow lin3e725_tag lin3f10_guard lin3f27_link.
Local Notation rOK := lin3f10_guard.rOK.
Definition apart d r (x:nat) : Prop := let P:=dP d in let t:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x) in
 let g1:=lin3xy4_rest.restForm P (lin3e570_row.rowPrice d r x) (lin3e570_row.rowPrice d r (S t)) (lin3e570_row.rowPrice d r (S (S t))) in
 ~lin3xw8b_num.thin7 P (Z.to_N g1) /\ ~lin3xz6_num.thinG P (Z.to_N g1).
Section Row.
Variables (d:ldat) (r:Z) (u i:nat).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Hypothesis E : lin3xw4_even.evenRow d r u i.
Hypothesis L : lin3xy4_cell.stripRow d y u.
Hypothesis Ph : u=t+3.
Let RA : lin3e42_fast.RegA P := proj1 E.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 E).
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma rest_at : (exists v,lin3xu2_core.cascade P 0 y=(nil,(P,P,lin3e775_seed.lowStart P y,v))) /\
 g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))%Z /\ (0<g1)%Z.
Proof. exact (lin3xy4_cell.rest_even d r u i E Ph Lo Hi). Qed.
Hypothesis Apart : apart d r u.
Local Notation fee := (lin3e271_full.train_cost P b c).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Theorem cell_front x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xu3_core.f1Read x0 P mg lin3f27_link.FV slot.
Proof.
 intros X01 R0 R1. apply (lin3xu3_core.exact_read _ x0 (4*P+12+(1-x0)));[lia|]. intros q s Q1 Q2 Fr.
  destruct (lin3xw4_even.fee_third d r u i E Ph) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xy4_cell.low_even d r u i E L) as Sl. pose proof (lin3xw4_even.row_mod d r u i E) as X3.
 pose proof L as (_ & Ld & (On & _) & H2 & J1 & J2 & W).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W (lin3xy4_cell.y_even d r u i E) Ld Sl On) as Fa. rewrite Ec in Fa.
 destruct Fa as (_ & _ & _ & All & Tk & T0 & Cb & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by lia.
 pose proof (lin3xy4_cell.early_even d r u i E (S t) ltac:(lia)) as Yb.
 pose proof (lin3xy4_cell.early_even d r u i E (S (S t)) ltac:(lia)) as Zb.
 pose proof (lin3xz6_num.need_G P (lin3xy4_cell.need_at P RA)) as Ne.
 destruct (lin3xy4_cell.fee_bounds P b c _ g1 _ _ RA D4 Yb Zb (conj (proj1 Cb) C4) Eg Pos Ne) as (Res & Up).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct (lin3xz6_num.pickG P (Z.to_N g1) Ne Res Up) as [T|Ready].
 - exfalso. exact (proj2 Apart T).
 - rewrite Gg in Ready.
   destruct (lin3xw8b_read.read_pairB true x0 mg P (Z.to_N (v-2))
     (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf q s
     X01 ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Ready Pb Rb Q1 Q2 Fr)
     as (o & l & e & S1 & Me & D1).
   exists o,l,e. split;[exact S1|]. split.
   + exact Me.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape.
     cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
End Row.
Section Apart.
Variables (k j:nat) (d:ldat) (r:Z) (u i:nat).
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Hypothesis El : dlam d=lin3e39_inst.lamT (S j).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S j).
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S (S j)).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Local Notation Cc := (lin3e39_inst.cT k (S j)).
Local Notation Kc := (5*lin3xy4_adic.Wd k (S j)-27*Z.of_nat (dP d)-42)%Z.
Hypothesis E : lin3xw4_even.evenRow d r u i.
Hypothesis Ph : u=t+3.
Local Notation a0 := (Z.of_nat k+Z.of_nat j+11)%Z.
Hypothesis Far : (a0<=2^Z.of_nat (S j)*Z.of_nat (S t-S t/2))%Z.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma dates_far : (a0<=2^Z.of_nat (S j)*Z.of_nat (S t-S t/2))%Z /\ (a0<=2^Z.of_nat (S j)*Z.of_nat (S (S t)-S (S t)/2))%Z.
Proof.
 split;[exact Far|]. eapply Z.le_trans;[exact Far|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|]. pose proof (Nat.div_mod_eq (S t) 2). pose proof (Nat.div_mod_eq (S (S t)) 2). pose proof (Nat.mod_upper_bound (S t) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S t)) 2 ltac:(lia)). lia.
Qed.
Lemma price_adic : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z.
Proof.
 pose proof dates_far as (D1 & D2). pose proof (proj1 (proj1 (proj1 (proj2 E)))) as Ld.
 split.
 - exact (lin3xz3_adic.marked k j (S j) K J d r (S t) (S t/2) Ld El Ek ltac:(apply Nat.Div0.div_le_upper_bound;lia) ltac:(lia)).
 - exact (lin3xz3_adic.marked k j (S j) K J d r (S (S t)) (S (S t)/2) Ld El Ek ltac:(apply Nat.Div0.div_le_upper_bound;lia) ltac:(lia)).
Qed.
Theorem rest_thin : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof. exact (lin3xy4_cell.thin_none k j (S j) P y b c (le_n _) K J Ep price_adic (proj1 E) (proj2 (proj2 (rest_at d r u i E Ph Lo Hi)))). Qed.
Theorem rest_thinG : ~lin3xz6_num.thinG P (Z.to_N g1).
Proof.
 destruct (lin3xy4_cell.thin_nums k j (S j) P y b c (le_n _) K J Ep price_adic) as (A1 & A2 & A3 & A4 & A5 & A6). pose proof (proj1 (proj1 (proj1 E))) as Big.
 exact (lin3xz6_num.thinG_none P Kc (8*a0) g1 A1 A2 A3 A4 A5 (proj2 (proj2 (rest_at d r u i E Ph Lo Hi))) (lin3xz6_num.need_G P (lin3xy4_cell.need_at P
  (proj1 E))) A6).
Qed.
Theorem cell_apart : apart d r u.
Proof. exact (conj rest_thin rest_thinG). Qed.
End Apart.
End lin3xz6_cell.

Module lin3zg_free.
(* Every unpaid row but the carrying one, on any deck: one theorem for the rows of pinch, fold, line and child, at any distance from the deadline.
   carries d r u     : date 0 mod 4 and 15 A <= 352 X, A the charge of the row's price: the only unpaid row that asks for a visit of the row above.
   freeRow           : lin3zg_deck.deckBase and deckTop, and in the collision cell (cellBand: date 0 mod 4,
    399.9 X < 15 A <= 472 X) the number premise lin3xz6_cell.apart (cell_apart: from the ladder's sizes).
   free_slot         : price under the toll: the row's turn leaves a slot that both registers read (lin3zg_deck.slotGiven), or the row carries.
   low_slot uses lin3zg_deck.deckBase and the cell premise above for prices up to AP. An odd date passes the slot back (odd_turns).
    At an even date with 15 A > 352 X the word falls down strip 0 or 1 (deep_given). With 15 A <= 352 X a date 2 mod 4 sells the gap (spent_turns) and a date 0 mod 4 carries.
   train : the price of a row with 15 A <= 352 X has a good start (middle_good, from the window). *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e227_upper lin3e573_order lin3e570_row lin3e93_sweep lin3xy2_tape.
Local Notation AP := lin3e9_unit.AP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation deepFront := lin3xw4_link.deepFront.
Local Notation slotGiven := lin3zg_deck.slotGiven.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Definition carries d r (u:nat) : Prop := (rowPrice d r u<=AP (dP d))%Z /\ u mod 4=0 /\ (15*chargeAt (dP d) (rowPrice d r u)<=352*4^Z.of_nat (dP d))%Z.
Definition cellBand d r (u:nat) : Prop := u mod 4=0 /\ (3999*4^Z.of_nat (dP d)<150*chargeAt (dP d) (rowPrice d r u))%Z /\
 (15*chargeAt (dP d) (rowPrice d r u)<=472*4^Z.of_nat (dP d))%Z.
Record freeRow d r (u i fb:nat) : Prop := { f_base : lin3zg_deck.deckBase d r u i; f_top : lin3zg_deck.deckTop d r u fb; f_apart : cellBand d r u ->
 lin3xz6_cell.apart d r u }.
Theorem middle_good P h y : lin3xu2_seed.windowed P h y -> lin3e774_residue.middle P y -> lin3e774_land.good P h (lin3e774_residue.startT P y).
Proof.
 intros W Mi. pose proof (proj1 (proj1 W)) as Size. destruct (lin3e774_residue.scale_div (S (S h)) P ltac:(lia)) as (v & V).
 assert (Rs:lin3xu2_seed.reseed P h y (lin3e774_residue.startT P y)) by (exists (-16*v)%Z;unfold lin3e774_residue.startT,lin3e775_seed.lowStart;rewrite V;ring).
 destruct (lin3xu2_seed.window_seed P h y _ W Rs) as (D & G). apply G. destruct Mi as (Lo & Hi).
 assert (A:lin3e774_clock.clock P (lin3e774_residue.startT P y) 0 P (lin3e774_residue.startT P y)) by (apply lin3e774_clock.first_clock;unfold lin3e774_residue.startT;lia).
 destruct (Z_le_gt_dec 0 (lin3e774_residue.startT P y)) as [X|X];[exact X|exfalso].
 pose proof (lin3e774_clock.far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)) as Fe. unfold lin3e774_residue.startT,lin3e774_residue.marginSize in *. lia.
Qed.
Section Low.
Variables (d:ldat) (r:Z) (u i:nat).
Hypothesis H : lin3zg_deck.deckBase d r u i.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation slot n := (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n) d y (returnFields d r u)).
Let RA := lin3zg_deck.k_reg _ _ _ _ H.
Let Pl := lin3zg_deck.k_plain _ _ _ _ H.
Let U13 := lin3zg_deck.k_date _ _ _ _ H.
Let Early := lin3zg_deck.k_early _ _ _ _ H.
Let Sc := lin3zg_deck.k_scale _ _ _ _ H.
Let Win := lin3zg_deck.k_wind _ _ _ _ H.
Let Y0 := lin3zg_deck.base_pos _ _ _ _ H.
Let Rd := lin3zg_deck.k_ready _ _ _ _ H (Nat.lt_succ_diag_r u).
Let Fm := lin3zg_row.forms _ RA.
Let Big : 976<=P := proj1 (proj1 RA).
Theorem train : (15*chargeAt P y<=352*X)%Z -> lin3e774_inside.trainPrice d y.
Proof. intro Ch. exact (conj Y0 (conj Ch (middle_good _ _ _ Win))). Qed.
Hypothesis Tl : (y<tollL P)%Z.
Hypothesis Cap : (y<=AP P)%Z.
Theorem low_plain : lin3xz1_plain.plainDate d r u i.
Proof. exact (conj RA (conj Pl (conj (lin3zg_deck.k_ready _ _ _ _ H) (conj (Nat.le_trans 12 13 _ ltac:(lia) U13) (conj Cap (conj Tl (conj Early
 (lin3zg_deck.k_clear _ _ _ _ H)))))))). Qed.
(* ---- an odd date *)
Local Notation given := (lin3zg_deck.given d r u i H Tl).
Theorem odd_turns : u mod 2=1 -> turnsTo d r u (lin3xz1_plain.oddSlot d r u).
Proof.
 intros Od T z j G a b (Pres & View & Tail) EF. destruct Rd as (V & _ & Rp & Du & Li & Mk). rewrite EF in View.
 destruct (lin3e766_view.odd_base d r u ltac:(lia) Od) as (j1 & G1 & b1 & E1). rewrite E1 in EF. injection EF as -> -> <- ->.
 destruct (lin3e766_turn.spare_room _ _ _ _ _ _ _ V Pres View) as (Mn & Rm). pose proof (lin3e732_parent.clock_keep d r u z T Pres) as Old.
 destruct (lin3e766_turn.spare_turn d r u G (runsB P b T) V Rp Du Li Mk (proj1 Old) Mn Rm (conj (lin3zg_deck.k_money _ _ _ _ H) Tl)) as (w & Y & Act & Kp).
 exists w,Y. split.
 - refine (lin3v09_root.walk_tail P _ _ T _ (runsB P b T) _ _ _ Act). cbn [runsZ]. rewrite !lin3e323_base.split_trail. reflexivity.
 - unfold lin3xz1_plain.oddSlot,lin3w36_row.crossOf. rewrite E1. change (valueAt d r u (u/2)) with y in Kp.
  rewrite (lin3w36_row.cross_shape d r u b T Cap j G) in Kp. exact Kp.
Qed.
Lemma odd_given : u mod 2=1 -> slotGiven d r u.
Proof.
 intro Od. exact (given _ _ _ (odd_turns Od) (lin3xz1_plain.odd_reads d r u i low_plain Od)).
Qed.
(* ---- a date 2 mod 4, 15 A <= 352 X *)
Section Two.
Hypothesis M4 : u mod 4=2.
Hypothesis Ch : (15*chargeAt P y<=352*X)%Z.
Lemma two_date : u=S (lin3e565_seed.thirdDate (thirdLength u)).
Proof. unfold lin3e565_tail.thirdLength,lin3e565_seed.thirdDate. pose proof (Nat.div_mod u 4 ltac:(lia)). pose proof (Nat.div_mod (u-9) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia. Qed.
Lemma two_room : (lin3e34_tr.MRof P y<=Z.of_N (lin3e767_fund.slotFee d r u)-4)%Z.
Proof.
 destruct Rd as (_ & L & _). assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof two_date as Eu. set (h:=thirdLength u) in *.
  unfold lin3e565_seed.thirdDate in Eu.
 assert (Rc:lin3e288_reserve.rich P (lin3e566_stream.rowGap d r h)).
 { destruct (lin3i49_form.token_row d r h RA (proj1 (proj2 Pl)) L2 ltac:(intros a Ha;unfold lin3e565_seed.thirdDate in Ha;apply Early;lia)) as (z & ((Lo & _) & _) & ->).
   pose proof (lin3e722_gap.paid_space P ltac:(lia)) as Sp. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia. }
 destruct (Early (lin3e565_seed.thirdDate h) ltac:(unfold lin3e565_seed.thirdDate;lia)) as (Q0 & _).
 unfold lin3e767_fund.slotFee. cbv zeta. fold h. apply (lin3e772_rich.full_paid P _ _ _ RA Rc Q0). unfold lin3e772_index.chargeAt in Ch. change (rowPrice d r u) with y. lia.
Qed.
Theorem spent_turns : turnsTo d r u (lin3e729_slots.slotRuns P (lin3xz1_spent.fields d r u)).
Proof.
 intros T z j G a b (Pres & View & Tail) EF. destruct Rd as (V & _ & Rp & Du & _ & Mk). pose proof (lin3e767_fund.phase_one d r u two_date) as E1.
 assert (Ev:u mod 2=0) by (pose proof (Nat.div_mod_eq u 4);replace u with ((2*(u/4)+1)*2) by lia;apply Nat.Div0.mod_mul).
 destruct (lin3xf4_cut.spent_visit d r u z T _ _ V Rp Du Mk ltac:(lia) Ev (train Ch) Tl two_room Pres (eq_trans View E1)) as (w & Act & Kp).
 pose proof (lin3e732_parent.clock_keep d r u z T Pres) as Old. rewrite Tail,View in *. rewrite EF in Old. cbn [List.tl] in *. change (runsZ (Pnx P) [] T) with T in *.
 exists w,T. split.
 - refine (lin3v09_root.walk_tail P _ _ T _ T _ _ _ Act). rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite lin3e323_base.split_trail. reflexivity.
 - rewrite (lin3xd7_spent.half_evenS u Ev),E1 in Kp. exact Kp.
Qed.
Lemma two_given : slotGiven d r u.
Proof.
 exact (given _ F1 FV spent_turns (lin3xz1_spent.spent_reads d r u i low_plain M4)).
Qed.
End Two.
(* ---- an even date, 15 A > 352 X *)
Section Deep.
Hypothesis Ev : u mod 2=0.
Hypothesis Lo : (352*X<15*chargeAt P y)%Z.
Lemma y_top : (100*y<=1066*X)%Z. Proof. destruct Fm as (Af & _ & Sz). clear - Af Sz Cap. lia. Qed.
Lemma even : lin3xw4_even.evenRow d r u i.
Proof.
 exact (conj RA (conj Pl (conj (lin3zg_deck.k_kap _ _ _ _ H) (conj (lin3zg_deck.k_ready _ _ _ _ H) (conj (Nat.le_trans 12 13 _ (Nat.le_succ_diag_r 12) U13) (conj
  (lin3zg_deck.k_money _ _ _ _ H) (conj Y0 (conj y_top (conj Ev Early))))))))).
Qed.
Lemma dd : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof. exact (lin3xw4_even.low_slot d r u i even ltac:(lia) Cap). Qed.
Section Strip.
Variable n : nat.
Hypothesis N1 : n<=1.
Hypothesis On : lin3xu2_core.onStrip P n y.
Let N2 : dh d+n<P. Proof. lia. Qed.
Let N3 : n<=P/2. Proof. assert (1<=P/2) by (apply Nat.div_le_lower_bound;lia). lia. Qed.
Lemma deep_turns : (exists j g b,returnFields d r u=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g) -> turnsTo d r u (slot n).
Proof.
 intros (js & g & b' & F & Fee) T z j G a b _ EF. rewrite EF in F. injection F as -> -> -> ->. rewrite EF. destruct Rd as (V & _ & Rp & Du & _).
 refine (lin3xx7_strip.deep_turn d r u V Rp ltac:(lia) ltac:(lia) Cap (fun P=>lin3xu2_row.cascadeBack P n) js g b' T _ Fee).
 exact (lin3xx7_strip.low_walk d r u V Rp Du (lin3xw4_even.old_intact d r u i even) ltac:(lia) ltac:(lia) Cap (proj1 Sc) n N2 Win On).
Qed.
Lemma strip_slot : u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P n y)<=3999*X)%Z -> slotGiven d r u.
Proof.
 intro Rz. pose proof (lin3xw4_even.row_mod d r u i even) as X3. pose proof (proj1 (proj2 Pl)) as D4.
 assert (Sd:exists j g b,returnFields d r u=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xx7_read.lowRead P n y g b /\
  lin3xw4_read.frontD b=deepFront u).
 { pose proof (lin3xx7_read.low_fallen P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) D4 X3 (proj1 Sc) N2 N3 Win Y0 Cap dd On) as F.
   unfold lin3xx7_read.lowRead,lin3xx7_read.roomFor. destruct (lin3xu2_core.cascade P n y) as [ws [[[q n0] T] v]] eqn:E.
    exact (lin3xw4_even.fall_fee d r u i (P/2) n q n0 ws T v even F Rz). }
 destruct Sd as (js & g & b & F & Fee & Dr & Ff). refine (given (slot n) (deepFront u) (deepFront u) (deep_turns (ex_intro _ js (ex_intro _ g (ex_intro _ b (conj
  F Fee))))) _).
 intros mg R0 R1 x0 X01. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff. split.
 - apply (lin3xv7_root.read_bound _ _ _ _ b X01).
   exact (lin3xx7_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) D4 X3 (proj1 Sc) N2 N3 Win Y0 Cap dd On x0 mg g b X01 R0 R1 Dr).
 - exact (lin3xz1_drops.low_slot1 P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) D4 X3 (proj1 Sc) N2 N3 Win Y0 Cap dd On x0 mg g b X01 R0 R1 Dr).
Qed.
End Strip.
Lemma cell_slot : cellBand d r u -> lin3xu2_core.onStrip P 0 y -> lin3xz6_cell.apart d r u -> slotGiven d r u.
Proof.
 intros (M4 & B1 & B2) On Ap. unfold lin3e772_index.chargeAt in B1,B2. pose proof (lin3xi2_spent.date40 _ M4 ltac:(lia)) as Ph.
  destruct (lin3xw4_even.fee_third d r u i even Ph) as (js & gf & F & Fee & _).
 assert (N:dh d+0<P) by lia. assert (L:lin3xy4_cell.stripRow d y u) by exact (conj Ev (conj Cap (conj (conj On M4) (conj (proj1 Sc) (conj N (conj (Nat.le_0_l _) Win)))))).
 refine (given (slot 0) FV FV (deep_turns 0 (Nat.le_0_l _) On (ex_intro _ js (ex_intro _ _ (ex_intro _ _ (conj F Fee))))) _). intros mg R0 R1 x0 X01.
 exact (conj (lin3xy4_cell.read_even d r u i even L Ph B1 B2 (proj1 Ap) x0 mg X01 R0 R1) (lin3xz6_cell.cell_front d r u i even L Ph B1 B2 Ap x0 mg X01 R0 R1)).
Qed.
Lemma deep_given : (cellBand d r u -> lin3xz6_cell.apart d r u) -> slotGiven d r u.
Proof.
 intro Ap. destruct Fm as (Af & _ & Sz). set (n:=if Z.leb (15*chargeAt P y) (472*X) then 0 else 1).
 assert (On:lin3xu2_core.onStrip P n y).
 { assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold n,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia.
    rewrite !lin3e774_residue.scaleS. change X with (scale P) in *.
   destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia. }
 destruct (Nat.eq_dec (u mod 4) 2) as [E|E];[exact (strip_slot n ltac:(unfold n;destruct (Z.leb _ _);lia) On (or_introl E))|]. unfold n in *.
  destruct (Z.leb_spec (15*chargeAt P y) (472*X)) as [L|L].
 - destruct (Z_lt_ge_dec (3999*X) (150*chargeAt P y)) as [T|T].
   + assert (B:cellBand d r u) by (split;[pose proof (Nat.div_mod_eq u 4);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.mod_upper_bound u 4
    ltac:(lia));lia|exact (conj T L)]). exact (cell_slot B On (Ap B)).
   + apply (strip_slot 0 (Nat.le_0_l _) On). right. unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. lia.
 - apply (strip_slot 1 (le_n _) On). right. unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. unfold lin3e772_index.chargeAt,lin3e774_residue.scale in *.
   rewrite (Nat2Z.inj_succ P),Z.pow_succ_r by lia. replace (2*(4*X)+0)%Z with ((2*X)*4)%Z by ring. rewrite Z.div_mul by lia. lia.
Qed.
End Deep.
Theorem low_slot : (cellBand d r u -> lin3xz6_cell.apart d r u) -> slotGiven d r u \/ carries d r u.
Proof.
 intro Ap. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 4 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 destruct (Nat.eq_dec (u mod 2) 1) as [Od|Ev];[left;exact (odd_given Od)|]. destruct (Z_lt_ge_dec (352*X) (15*chargeAt P y)) as [Lo|Ch];[left;exact (deep_given
  ltac:(lia) Lo Ap)|].
 destruct (Nat.eq_dec (u mod 4) 2) as [M|M];[left;exact (two_given M (Z.ge_le _ _ Ch))|right]. split;[exact Cap|]. split;[lia|exact (Z.ge_le _ _ Ch)].
Qed.
End Low.
Theorem carry_read d r u i : lin3zg_deck.deckBase d r u i ->
 (rowPrice d r u<tollL (dP d))%Z -> carries d r u ->
 lin3zg_deck.nearReads (dP d) (trailRuns [lin3e768_pass.backGap (dP d) (rowPrice d r u)
   (lin3e570_slots.feeAt d r (lin3e565_seed.thirdDate (thirdLength u)))]) lin3f27_link.FE F1.
Proof.
 intros H Tl (Cap & M4 & Ch) mg R0 R1 x X.
 exact (lin3xz6_carry.carry_reads d r u i (low_plain d r u i H Tl Cap) M4 Ch x mg X R0 R1).
Qed.
Theorem free_slot d r u i fb : freeRow d r u i fb -> (rowPrice d r u<tollL (dP d))%Z -> slotGiven d r u \/ carries d r u.
Proof.
 intros H Tl. pose proof (f_base _ _ _ _ _ H) as B. destruct (Z_lt_ge_dec (AP (dP d)) (rowPrice d r u)) as [Mi|Mi];[left;exact (lin3zg_deck.over_slot _ _ _ _ B
  Tl _ (f_top _ _ _ _ _ H) Mi)|].
 exact (low_slot _ _ _ _ B Tl (Z.ge_le _ _ Mi) (f_apart _ _ _ _ _ H)).
Qed.
Lemma elapsed_Z k j u t : lin3xw7_clock.dateOK k (S j) u -> u<=2*t+3 ->
 (Z.of_nat (k+j+11)<=2^Z.of_nat (S j)*Z.of_nat t)%Z.
Proof.
 intros D L. pose proof (proj1 (lin3xw7_clock.elapsed k (S j) u t D L)) as A.
 replace (k+j+11) with (k+S j+10) by lia. apply Nat2Z.inj_le in A.
 rewrite Nat2Z.inj_mul,Nat2Z.inj_pow in A. exact A.
Qed.
Theorem band_apart k j d r u i : 6<=k -> j+4<=k -> dlam d=lin3e39_inst.lamT (S j) -> dkap d=lin3e39_inst.kapT k (S j) -> dP d=lin3e38_lvl.PL k (S (S j)) ->
 lin3zg_deck.deckBase d r u i ->
 (Z.of_nat (k+j+11)<=2^Z.of_nat (S j)*Z.of_nat (S (u-3)-S (u-3)/2))%Z -> cellBand d r u -> lin3xz6_cell.apart d r u.
Proof.
 intros K J El Ek Ep H Far (M4 & B1 & B2). pose proof (lin3zg_deck.k_date _ _ _ _ H) as U13. pose proof (lin3xi2_spent.date40 _ M4 ltac:(lia)) as Ph.
  destruct (lin3zg_row.forms _ (lin3zg_deck.k_reg _ _ _ _ H)) as (Af & _ & Sz).
 unfold lin3e772_index.chargeAt in B1,B2. refine (lin3xz6_cell.cell_apart k j d r u i K J El Ek Ep (even d r u i H ltac:(clear - B2 Af Sz;lia) _) Ph _ B1 B2).
 - pose proof (Nat.div_mod_eq u 4). replace u with (2*(u/4)*2) by lia. apply Nat.Div0.mod_mul.
 - replace (lin3e565_seed.thirdDate (thirdLength u)) with (u-3) by lia. rewrite !Nat2Z.inj_add in Far. exact Far.
Qed.
(* The lower bound on u already suffices at the earlier fee date.
   The same estimate covers the current price and its distance to the toll. *)
Theorem free_at k j d r u : 6<=k -> j+5<=k ->
 dlam d=lin3e39_inst.lamT (S j) -> dkap d=lin3e39_inst.kapT k (S j) -> dP d=lin3e38_lvl.PL k (S (S j)) ->
 lin3zg_deck.deckBase d r u (S j) -> dh d<lin3xz3_adic.floorR k j -> lin3xw7_clock.dateOK k (S j) u ->
 freeRow d r u (S j) (lin3xz3_adic.floorR k j).
Proof.
 intros K J El Ek Ep B H F. pose proof (Nat.Div0.mul_div_le (S (u-3)) 2).
 pose proof (elapsed_Z k j u (S (u-3)-S (u-3)/2) F ltac:(lia)) as Age.
 split;[exact B| |exact (band_apart k j d r u (S j) K ltac:(lia) El Ek Ep B Age)].
 split;[exact H|]. pose proof (proj1 (proj1 (lin3zg_deck.k_plain _ _ _ _ B))) as Ld.
 apply (lin3xz3_adic.value_adicAt k j (S j) (le_n _) K ltac:(lia) d r u (u/2) Ld El Ek Ep);[apply Nat.Div0.div_le_upper_bound;lia|].
 apply (elapsed_Z k j u _ F). pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
End lin3zg_free.

Module lin3xz3_inst.
(* The untied rows of pinch, fold and child (lin3xu0_row.rD k j, 6 <= k, j + 5 <= k) satisfy lin3zg_free.freeRow with floor lin3xz3_adic.floorR k j.
 *)
Import lin3e41_tow lin3xv6_kind.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation floorR := lin3xz3_adic.floorR.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation y := (price k j).
Lemma dh_floor : dh d<floorR k j.
Proof.
 unfold lin3xz3_adic.floorR. clear. destruct j as [|[|z]];[change (k+7<8*(k+0)+80)|change (k+9<8*(k+1)+80)|change (lin3e270_range.span k (lin3e584_row.rowIndex z)<8*(k+S (S z))+80);unfold lin3e270_range.span,lin3e584_row.rowIndex];lia.
Qed.
Theorem base_row : u<m -> lin3zg_deck.deckBase d r u (S j).
Proof.
 intro Lt. pose proof (lin3xy4_law.floor_of k j K J5) as F. pose proof (lin3xu0_row.row_ready k j K J Lt) as Rd.
 split;[exact (lin3xu0_row.row_reg k j K J)|exact (lin3xu0_row.row_plain k j K J)| |intros _;exact Rd|lia| |exact (lin3xu0_row.row_fund k j K J)|exact (lin3xy4_law.clear_of k j K J5 (S u) ltac:(lia))
  |exact (lin3xw4_row.row_scale k j K J)|].
 - rewrite (lin3xu0_row.row_kap k j K J). exact (lin3e305_room.kap_all k (S j) ltac:(lia)).
 - destruct (lin3xu0_row.date_stop k j K) as (_ & [E|E] & _);[lia|exact E].
 - apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
Qed.
Theorem free_row : u<m -> lin3zg_free.freeRow d r u (S j) (floorR k j).
Proof.
 intro Lt. pose proof (base_row Lt) as B. pose proof (lin3xu0_row.row_lam k j K J) as El. pose proof (lin3xu0_row.row_kap k j K J) as Ek.
  pose proof (lin3xu0_row.row_size k j K J) as Ep.
 exact (lin3zg_free.free_at k j d r u K J5 El Ek Ep B dh_floor (lin3xw7_clock.at_row k j _ (lin3xw7_ready.floor52_6 k j K J5))).
Qed.
End Row.
End lin3xz3_inst.

Module lin3xy4_gate.
(* A row may send one last visit before it starts returning. The two
   earlier rows, later profiles and the line use the same transfer. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e227_upper lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e570_slots lin3e570_ready
 lin3e572_step lin3e583_block lin3e583_link lin3e653_start lin3e666_tail lin3e672_lean lin3e674_clock lin3e729_caller lin3e771_resume lin3e772_index
 lin3xu0_row lin3xu0_state lin3xx7_ready lin3xx7_slot lin3zg_deck.
Local Opaque rowPrice feeAt horizonY tollL childClock.
Lemma send_visit d r i h u m A R U z c :
 let P:=dP d in let x:=rowPrice d r u in let t:=thirdDate h in
 deckBase d r u i -> u=t+3 -> u<m -> (x<tollL P)%Z ->
 (15*chargeAt P x<=352*4^Z.of_nat P)%Z ->
 (forall l,l<=h -> routePaid d r l) -> priceAccepts d r t x ->
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 walks (Pnx P) (childClock d r h) [] R [] U ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (afterExtra d r u m (feeAt d r t) U) m [] dst.
Proof.
 intros P x t Bs E Lt Low Ch Pay Win Flex Walk Child Start (Pres & View & Tail).
 pose proof (k_reg _ _ _ _ Bs) as Reg. pose proof (k_fund _ _ _ _ Bs) as F.
 pose proof (proj1 (k_plain _ _ _ _ Bs)) as V.
 pose proof (wide_slot d r t u Reg (proj1 (proj2 (proj2 V))) E F Ch Win) as Sl.
 destruct (last_send d r h u Reg E Pay F (base_pos _ _ _ _ Bs)) as [Room Sent].
 rewrite <-Sent in Child.
 pose proof (lin3e768_prior.phase_three d r u) as B. cbv zeta in B.
 assert (L:thirdLength u=h) by (rewrite E;exact (lin3i09_fee.third_len h 3 ltac:(lia))).
 rewrite L in B. rewrite (B E) in View.
 exact (lin3e774_resume.train_pair A d r i u m z R c _ _ _ U Flex Walk Lt
   (fun _=>k_ready _ _ _ _ Bs (Nat.lt_succ_diag_r u)) (conj (k_money _ _ _ _ Bs) Low)
   (lin3zg_free.train _ _ _ _ Bs Ch) Sl Room Tail Child Start Pres View).
Qed.

Section Gate.
Variables k j:nat.
Hypothesis K : 6<=k.
Hypothesis J : j+5<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation x := (rowPrice d r u).
Local Notation h := (thirdLength u).
Lemma next_input :
 childClock d r h=rowIn (rD k (S j)) (rR k (S j)) (rM k (S j)).
Proof.
 assert (B:rR k (S j)=nextBase d r).
 { destruct j as [|[|i]];[exact (eq_sym (lin3i49_final.third_base k K))|reflexivity|reflexivity]. }
 rewrite B. refine (input_next d _ r h _).
 split;[exact (row_next_size k j K ltac:(lia))|].
 split.
 - rewrite !row_lam by lia. reflexivity.
 - rewrite row_lam,!row_kap,row_size by lia. reflexivity.
Qed.

Hypothesis Lt : u<m.
Hypothesis W : lin3zg_free.carries d r u.
Let Bs := lin3xz3_inst.base_row k j K J Lt.
Let Fund := k_fund _ _ _ _ Bs.

Lemma phase0 : u=thirdDate h+3.
Proof.
 exact (lin3xi2_spent.date40 _ (proj1 (proj2 W))
   (Nat.le_trans 12 13 _ ltac:(lia) (k_date _ _ _ _ Bs))).
Qed.

Lemma visit_window t p : t+2<u -> t mod 4=1 -> priceAccepts d r t p.
Proof.
 intros H M. destruct j as [|[|z]].
 - exact (lin3e596_hit.regular_accept3 k t p K M).
 - pose proof (computed_third k K) as Y. change (t+2<horizonY k) in H.
   exact (lin3e597_land.regular_accept4 k _ t p K (computed_second k K)
      (Nat.lt_le_trans _ _ _ H (proj1 (proj2 Y))) M).
 - destruct (lin3e562_fields.slot_offsets t M) as (A & B & _).
   exact (lin3e648_mark.row_pair k z (k-z-6) _ K ltac:(lia)
     (lin3e687_link.row_facts k z (k-z-6) ltac:(lia)) (S t) p (eq_trans (eq_sym A) B)).
Qed.

(* Every completed block follows from this row's prices alone. *)
Lemma earlier_blocks : forall l,l<=h -> routePaid d r l.
Proof.
 intros l L. pose proof phase0 as E.
 assert (T:localDate l+3<u) by (unfold thirdDate in E;unfold localDate;lia).
 assert (F:forall a,localDate l<=a<localDate l+4 -> rowFund d r a)
   by (intros a A;apply Fund;lia).
 split;[exact F|]. pose proof (proj1 (k_plain _ _ _ _ Bs)) as V.
 refine (paid_route d r (localDate l) (k_reg _ _ _ _ Bs) (proj1 (proj2 (proj2 V)))
   (fun a A=>F a ltac:(lia)) (visit_window (localDate l) _ ltac:(lia) _)).
 symmetry. apply (Nat.mod_unique _ _ (1+l));unfold localDate;lia.
Qed.

Lemma last_window : priceAccepts d r (thirdDate h) x.
Proof.
 apply visit_window;[pose proof phase0;lia|].
 symmetry. apply (Nat.mod_unique _ _ (2+h));unfold thirdDate;lia.
Qed.

Lemma wide_raises : raisedOK k (S j).
Proof.
 assert (Jk:S j+4<=k) by lia. pose proof W as (_ & M4 & Ch). pose proof (k_date _ _ _ _ Bs) as X13.
 assert (X12:12<=u) by lia. pose proof (lin3xw3_low.date_floor6 k j ltac:(lia) ltac:(lia)) as F49. unfold raisedOK. cbv zeta.
 pose proof (lin3xu0_row.row_is k j K ltac:(lia)) as R. pose proof (lin3xu0_row.row_is k (S j) K Jk) as R'.
 pose proof (lin3exv_dates.extra_row k j _ _ _ _ (rU k j) K R R' M4 X12) as Lk. change (lin3e565_tail.thirdLength (rU k j)) with (rM k (S j)) in Lk.
 refine (lin3exv_edge.extra_total k (S j) _ _ _ _ K R' _ Lk _).
 - cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. apply (Nat.div_le_lower_bound (rU k j-9) 4 2);lia.
 - unfold lin3e772_index.chargeAt in Ch. rewrite <-(lin3xu0_row.row_size k j K ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
Qed.
End Gate.
End lin3xy4_gate.

Module lin3xz1_state.
(* A row may leave a different front after the extra visit at its deadline. *)
(* Every row is a sequence of turns above one stored slot. A retained
   slot starts at the row date. A replacement starts a day later, after
   the first visit. In either case the marker starts at half the original row date, rounded down. *)
Import Individual62 ES_v3 lin3r_rules List Arith Lia NArith ZArith Bool lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3e729_caller lin3e766_roll
 ListNotations.
Local Open Scope nat_scope.
Local Notation run := lin3b2_rle.run.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation front := lin3f27_link.front.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation returnedRow := lin3e729_caller.returnedRow.
Local Notation walks := lin3e672_lean.walks.
Record xstate := Row {
 firstDate : nat;
 savedSlot : list run -> list run;
 regularFront : front;
 fromF1 : front;
 xCarry : bool
}.
Definition retained d r u :=
 let v:=lin3e729_caller.returnFields d r u in
 Row u (lin3e729_slots.slotRuns (dP d) v)
   (lin3f27_link.botFront lin3f27_link.FE v) (lin3v23_rowt.botFront4 F1 v) false.
Definition atDate d r u m st T :=
 lin3e766_roll.afterPasses d r (firstDate st) (u/2) m (savedSlot st T).
(* The incoming front only matters if no turn has been taken. *)
Definition exitAt m b f st :=
 lin3xy0_link.next (firstDate st=?m) (regularFront st) (fromF1 st) b f.
Definition original k j := retained (rD k j) (rR k j) (rU k j).
Definition xrowB k j b := atDate (rD k j) (rR k j) (rU k j) (lin3xu0_state.lim k j b).
Definition xrowG k j b := lin3f27_link.rowGrow (rD k j) (rR k j) (rU k j) (lin3xu0_state.lim k j b).
Definition nextFront k j := exitAt (rM k j).
(* A visit of row j may send one visit to row j+1 at its deadline. *)
Definition Child k j (c:bool) (R U:list run) : Prop := if c then walks (dP (rD k (S j))) (rowIn (rD k (S j)) (rR k (S j)) (rM k (S j))) [] R [] U else U=R.
Definition Raises k j (st:xstate) : Prop := forall T,lin3e672_lean.walks (dP (lin3xu0_row.rD k j)) (rowIn (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) (lin3xu0_row.rM k j)) [] (xrowB k j false st T) [] (xrowB k j true st T).
(* The two heads differ by at most one unit, and only after the
   extra visit. Each slot increases the margin by exactly one. *)
Definition readHeight k j (c b:bool) :=
 if b && negb c then S (xrowG k j b) else xrowG k j b.
Definition rowRead k j (c b:bool) st fr :=
 lin3xy0_link.readAt (dP (rD k j)) c b (lin3xu0_state.lim k j b-S (rU k j))
   (readHeight k j c b) fr (nextFront k j b fr st) (xrowB k j b st).
Definition allowed k j (b:bool) fr :=
 b=true -> lin3xu0_state.canRaise k j /\ lin3xu0_state.raisedOK k j /\ fr<>FV.
(* All uses of a row share its slot and first date. A carry describes
   the request to the following row independently of that row's state. *)
Record xFact k j st : Prop := {
 shape : st=original k j \/ (rU k j<rM k j /\
   (lin3xv6_kind.price k j<lin3xv6_kind.rowToll k j)%Z /\ firstDate st=S (rU k j));
 forward : forall A R U z c,lin3e666_tail.flexible (dP (rD k j)) A ->
   lin3e674_clock.walkingVisits (dP (rD k j)) (rowIn (rD k j) (rR k j)) (rM k j) A ->
   Child k j (xCarry st) R U -> A R (rU k j) z c -> returnedRow (rD k j) (rR k j) (rU k j) z [] ->
   exists dst,c -[tm]->* dst /\ A (xrowB k j false st U) (rM k j) [] dst;
 more : lin3xu0_state.canRaise k j -> Raises k j st;
 bounds : 13<=rU k j /\ rU k j<=rM k j /\ 128<=dP (rD k j);
 read_row : forall c b fr,allowed k j b fr -> rowRead k j c b st fr;
 sends : xCarry st=true -> rU k j mod 4=0 /\ lin3xu0_state.raisedOK k (S j) /\
   forall b f,nextFront k j b f st<>FV
}.
(* Index each row by its position in the stack. The date and deadline
   are determined by k and j. The carry selects the next deadline. *)
Fixpoint xrowsB k j b (sts:nat->xstate) len (T:list run) : list run :=
 match len with
 | 0 => T
 | S t => xrowB k j b (sts j) (xrowsB k (S j) (xCarry (sts j)) sts t T)
 end.
End lin3xz1_state.

Module lin3xy2_rows.
(* The line uses the same slot as the ordinary stack. There is no
   separate word for the final root visit. It is one more turn of the
   first row, before the optional extra turn requested by the root. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e565_seed lin3e570_row lin3e570_ready lin3xy2_tape lin3xz1_state.
Local Notation deadline := lin3xy0_link.deadline.
Definition path d r h u m :=
 thirdDate h<=u<=m /\ u<=thirdDate h+3 /\ lin3e42_fast.RegA (dP d) /\
 (forall j,j<=h -> lin3e583_block.routePaid d r j) /\
 (forall a,thirdDate h<=a<u -> rowFund d r a).

Definition through d r h u st t : Prop := forall A R U z c,
 lin3e666_tail.flexible (dP d) A -> lin3e674_clock.walkingVisits (dP d) (rowIn d r) t A ->
 advance (xCarry st) (Pnx (dP d)) (childClock d r h) R U ->
 A R u z c -> lin3e729_caller.returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (atDate d r u t st U) t [] dst.

(* A replacement is available at u+1. In a tie the date is u itself
   and the original slot is already there. The same bounds include
   the last call at m-1 whenever u < m-1. *)
Definition lineSlot cy b d r h u m st :=
 xCarry st=cy /\
 (forall t,Nat.min (S u) m<=t<=m -> through d r h u st t) /\
 (forall t,Nat.min (S u) m<=t<deadline m b -> forall T,
   lin3e672_lean.walks (dP d) (rowIn d r t) [] (atDate d r u t st T) []
     (atDate d r u (S t) st T)) /\
 (forall fr,(b=true -> fr<>lin3f27_link.FV) ->
   lin3xy0_link.rowRead d r u m (firstDate st) true b (savedSlot st)
     (regularFront st) (fromF1 st) fr) /\
 (cy=true -> forall fr,exitAt m b fr st<>lin3f27_link.FV).

Definition lineRow cy b d r h u m :=
 path d r h u m /\ exists st,lineSlot cy b d r h u m st.
End lin3xy2_rows.

Module lin3xy6_rows.
(* The original slot remains available even when it ties the deadline.
   A positive number of turns implies that the toll has been paid. *)
Import List lin3xu0_state lin3xz1_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Section Retained.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J5 : j+5<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Lemma retained_read c b fr : Good k j -> allowed k j b fr ->
 rowRead k j c b (original k j) fr.
Proof.
 intros G A. pose proof G as (U & _ & Last). assert (J:j+4<=k) by lia.
 pose proof (lin3xu0_row.row_basic k j K J) as B.
 pose proof (proj1 (lin3xu0_row.date_stop k j K)) as Um.
 apply (lin3xt0_krow.read_returned d r (S j) x m c b fr B ltac:(lia) Um).
 intro L. assert (Can:canRaise k j) by (destruct b;[exact (proj1 (A eq_refl))|left;exact L]).
 split;[exact (extra_ready k j K J Can)|].
 split;[exact (lin3xw7_ready.row_clear6 k j x K J5 (le_n _))|].
 split;[exact (extra_paid k j G Can)|].
 destruct b.
 - destruct (A eq_refl) as (_ & [Sv|Sp] & Nf).
   + left. cbn [lin3xy0_link.deadline]. replace (S m-1) with m by lia.
     exact (saved_pos k j m K J ltac:(lia) Sv).
   + right. exact (conj eq_refl (conj Nf Sp)).
 - left. exact (saved_pos k j (m-1) K J ltac:(lia) Last).
Qed.
End Retained.
End lin3xy6_rows.

Module lin3xz1_rows.
(* Every unpaid row turns once and leaves a slot. For a carry that
   slot is the ordinary slot at the next date, above the raised child.
   Whether there is time for another turn affects only the reading. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3xu0_state lin3xv6_kind lin3xz1_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Opaque lin3e570_slots.feeAt.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP d).
Local Notation y := (price k j).
Local Notation nextSlot := (trailRuns [lin3e768_pass.backGap P y
   (lin3e570_slots.feeAt d r (thirdDate (thirdLength u)))]).
Hypothesis Low : (y<rowToll k j)%Z.
Hypothesis Lt : u<m.
Let Bs := lin3xz3_inst.base_row k j K J5 Lt.
Lemma visit :
 exists c Sl f f1,
   (forall A R U z c0,lin3e666_tail.flexible P A ->
    lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) m A -> Child k j c R U ->
    A R u z c0 -> lin3e729_caller.returnedRow d r u z [] ->
    exists dst,c0 -[tm]->* dst /\ A (lawRow k j m Sl U) m [] dst) /\
   lin3zg_deck.nearReads P Sl f f1 /\
   (c=true -> u mod 4=0 /\ raisedOK k (S j) /\ f<>FV /\ f1<>FV).
Proof.
 destruct (lin3zg_free.free_slot _ _ _ _ _ (lin3xz3_inst.free_row k j K J5 Lt) Low)
   as [(Sl & f & f1 & Vs & Rd)|Cr].
 - exists false,Sl,f,f1. split;[|split;[exact Rd|intros E;discriminate E]].
   intros A R U z c0 Fl Wk Ch. cbn [Child] in Ch. subst U.
   exact (Vs m A R z c0 Lt Fl Wk).
 - exists true,nextSlot,FE,F1. split.
   + intros A R U z c0 Fl Wk Cd St Out. cbn [Child] in Cd.
     rewrite <-(lin3xy4_gate.next_input k j K J5),
       (lin3xu0_row.row_next_size k j K ltac:(lia)) in Cd.
     exact (lin3xy4_gate.send_visit d r (S j) (thirdLength u) u m A R U z c0
       Bs (lin3xy4_gate.phase0 k j K J5 Lt Cr) Lt Low (proj2 (proj2 Cr))
       (lin3xy4_gate.earlier_blocks k j K J5 Lt Cr)
       (lin3xy4_gate.last_window k j K J5 Lt Cr) Fl Wk Cd St Out).
   + split;[exact (lin3zg_free.carry_read _ _ _ _ Bs Low Cr)|].
     intros _. split;[exact (proj1 (proj2 Cr))|].
     split;[exact (lin3xy4_gate.wide_raises k j K J5 Lt Cr)|split;discriminate].
Qed.
End Row.
End lin3xz1_rows.

Module lin3xz3_rows.
(* One classification for both readers of the retained slot. *)
Import List lin3e41_tow lin3e9_unit lin3e573_order lin3xu0_state lin3xv6_cover lin3xz1_state.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Opaque lin3e9_unit.AP lin3e573_order.valueAt.
Lemma settled_row k j : 6<=k -> j+5<=k -> 13<=rU k j ->
 (lin3e573_order.valueAt (rD k j) (lin3xu0_row.rR k j) (rM k j-1) 0<=lin3e9_unit.AP (dP (rD k j)))%Z ->
 rU k j=rM k j \/ lin3xv6_cover.paid k j -> exists st,xFact k j st.
Proof.
 intros K J5 U Z0 T. assert (J:j+4<=k) by lia.
 assert (G:Good k j).
 { split;[exact U|]. split;[|exact Z0]. destruct T as [Eq|(_ & Pd)];[left;lia|right;exact Pd]. }
 exists (original k j). constructor.
 - left. reflexivity.
 - intros A R X z c Fl Wk Ch Start Out. change (X=R) in Ch. subst X.
   exact (lin3xu8_pass.pass_row _ _ (S j) (rU k j) (rM k j) A c z R Fl Wk ltac:(lia)
     (lin3xu0_row.date_stop k j K) (lin3xu0_row.row_ready k j K J) (proj1 (proj2 G)) Start Out).
 - intros Can T0. exact (lin3xy4_raise.raise_retained k j K J T0 G Can).
 - pose proof (lin3xu0_row.row_wide k j K J) as Big.
   refine (conj U (conj (proj1 (lin3xu0_row.date_stop k j K)) _)). lia.
 - intros c b f. exact (lin3xy6_rows.retained_read k j K J5 c b f G).
 - discriminate.
Qed.
End lin3xz3_rows.

Module lin3xy4_cut.
(* A replacement starts exactly one date later. Its first stored
   marker and its following turns have the ordinary guard conditions. *)
Import lin3xu0_state lin3xv6_kind.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e671_law.rootDate.
Lemma unpaid k j :
 6<=k -> j+5<=k -> rU k j<rM k j -> (price k j<rowToll k j)%Z ->
 0<lin3e659_bound.wideMarker (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) (rM k j-1) ->
 exists st,lin3xz1_state.xFact k j st.
Proof.
 intros K J Lt Low Last. assert (J4:j+4<=k) by lia.
 set (x:=rU k j) in *. set (m:=rM k j) in *.
 set (d:=lin3xu0_row.rD k j) in *. set (r:=lin3xu0_row.rR k j) in *.
 pose proof (lin3xz3_inst.base_row k j K J Lt) as Bs.
 pose proof (lin3zg_deck.k_date _ _ _ _ Bs) as U.
 destruct (lin3xz1_rows.visit k j K J Low Lt) as (c & Sl & f & f1 & Vs & Rd & C).
 pose proof (lin3xu0_row.row_wide k j K J4) as Big. fold d x in U,Big.
 exists (lin3xz1_state.Row (S x) Sl f f1 c). constructor.
 - right. exact (conj Lt (conj Low eq_refl)).
 - exact Vs.
 - intros _ T. exact (lin3zg_deck.slot_raise _ _ _ _ Bs Low m (Sl T) Lt).
 - fold d x m. lia.
 - intros head b fr Rs.
   exact (lin3zg_deck.slot_read _ _ _ _ Bs Low Sl f f1 m head b fr Rd Lt Last
     (fun E=>proj2 (Rs E))).
 - intro E. destruct (C E) as (M4 & Up & N & N1).
   split;[exact M4|]. split;[exact Up|].
   intros b fr. unfold lin3xz1_state.nextFront,lin3xz1_state.exitAt.
   cbn [lin3xz1_state.firstDate lin3xz1_state.regularFront lin3xz1_state.fromF1]. fold m.
   destruct (S x=?m),b,fr;assumption.
Qed.

Theorem row_stateC k j : 6<=k -> j+5<=k -> 24<=rootDate k ->
 exists st,lin3xz1_state.xFact k j st.
Proof.
 intros K6 J C2. assert (J4:j+4<=k) by lia.
 assert (Low:forall i,i+5<=k -> 13<=rU k i).
 { intros i I. pose proof (lin3xw3_low.date_floor6 k i K6 I). lia. }
 pose proof (Low j J) as U. pose proof (proj1 (lin3xu0_row.date_stop k j K6)) as Bound.
 pose proof (zero_low k j K6 J4 C2 (fun i Q=>Low i ltac:(clear -Q J;lia))) as Z0.
 destruct (Nat.eq_dec (rU k j) (rM k j)) as [TieD|Untied].
 { apply (lin3xz3_rows.settled_row k j K6 J U Z0). left. exact TieD. }
 destruct (Z_lt_ge_dec (price k j) (rowToll k j)) as [Under|PaidD].
 2:{ apply (lin3xz3_rows.settled_row k j K6 J U Z0). right. exact (conj Untied (Z.ge_le _ _ PaidD)). }
 apply (unpaid k j K6 J ltac:(lia) Under).
 exact (saved_pos k j (rM k j-1) K6 J4 ltac:(lia) Z0).
Qed.
End lin3xy4_cut.

Module lin3xz1_pass.
(* On entry, pass every row from three up. The row above
   a carrying row takes one more visit at its deadline. *)
Import lin3r_rules lin3e221_loop lin3e41_tow lin3e570_row lin3e584_row lin3e584_plan lin3e650_root lin3e653_start lin3e666_tail lin3e674_clock
 lin3e729_caller lin3e729_inner lin3e763_chain lin3e764_frame lin3xu0_row lin3xz1_state.
Definition nextOK k j c (sts:nat->xstate) len : Prop :=
 c=true -> 0<len /\ Raises k j (sts j).
Lemma next_walk k j c sts len X : nextOK k (S j) c sts len ->
 Child k j c (xrowsB k (S j) false sts len X) (xrowsB k (S j) c sts len X).
Proof.
 intro H. unfold Child. destruct c;[|reflexivity]. destruct (H eq_refl) as (L & A).
 destruct len;[lia|exact (A _)].
Qed.
(* Pass one row from any flexible walking state. *)
Theorem pass_x k j A c z X sts len :
 let d:=rD k j in let r:=rR k j in let u:=rU k j in let m:=rM k j in
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A -> returnedRow d r u z [] ->
 nextOK k (S j) (xCarry (sts j)) sts len -> xFact k j (sts j) -> A (xrowsB k (S j) false sts len X) u z c ->
 exists dst,c -[tm]->* dst /\ A (xrowsB k j false sts (S len) X) m [] dst.
Proof.
 intros d r u m Fl Walk Out Nx F Start. cbn [xrowsB].
 exact (forward _ _ _ F A _ _ z c Fl Walk (next_walk k j _ sts len X Nx) Start Out).
Qed.

(* The same condition on rows three and up suffices for either reader. *)
Definition Ready k (sts:nat->xstate) :=
 forall j,1<=j -> j+5<=k -> xFact k j (sts j) /\
 (xCarry (sts j)=true -> j+6<=k /\ lin3xu0_state.canRaise k (S j)).

(* Return to a row, using that row's own walking law even when
   its stop comes earlier than its deadline. *)
Lemma return_row n j R c :
 let k:=level n in let d:=rD k j in let r:=rR k j in
 let A:=callerState n (parents k j) d r in
 6<=k -> j+5<=k ->
 callerState n (parents k (S j)) (rD k (S j)) (rR k (S j)) R (rM k (S j)) [] c ->
 walkingVisits (dP d) (rowIn d r) (through k j) A /\
 exists dst z,c -[tm]->* dst /\ A R (rU k j) z dst /\ returnedRow d r (rU k j) z [].
Proof.
 intros k d r A K J Start.
 destruct (carry_frame k j K ltac:(lia)) as [Clock Due].
 pose proof (walking_clock n (parents k j) (dP d) (rowIn d r) (through k j)
   _ K (computed_second k K) Clock Due) as Walk.
 assert (U:rU k j<=through k j) by (destruct j;[apply le_n|exact (proj1 (date_stop k _ K))]).
 pose proof (lin3xw3_low.date_floor6 k _ K J).
 split;[exact Walk|].
 exact (return_caller n (parents k j) d r (rU k j) _ _ _ [] c ltac:(lia)
   (lin3i36_visit.flat_of_walking _ _ _ _ _ U Walk)
   (fun l H=>row_fund k j K ltac:(lia) l (proj2 H)) Start).
Qed.

(* The clock at the top is ten because the last row stops at 49.
   Each descent reads the short final stretch and then passes that row.
   At row two we leave the returned row for the root reader. *)
Theorem pass_all n i sts X c :
 let k:=level n in k=i+6 -> Ready k sts ->
 callerState n (leaders k i) (profile k i) (amount k i) X 10 [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (xrowsB k 1 false sts (S i) X) dst.
Proof.
 intros k Ki G Start. assert (K:6<=k) by lia.
 assert (D:forall j len s,j+len=S i ->
   callerState n (parents k (S j)) (rD k (S j)) (rR k (S j))
     (xrowsB k (S j) false sts len X) (rM k (S j)) [] s ->
   exists dst,s -[tm]->* dst /\ beforeTwo n (xrowsB k 1 false sts (S i) X) dst).
 { clear c Start. induction j as [|j IH];intros len s L At.
   - change (len=S i) in L. subst len.
     destruct (return_row n 0 _ s K ltac:(lia) At) as (_ & dst & w & Run & End).
     exists dst. split;[exact Run|]. exists w. exact End.
   - assert (J:S j+5<=k) by lia.
     destruct (return_row n (S j) _ s K J At) as (W & mid & w & Run & End & Out).
     destruct (G (S j) ltac:(lia) J) as [F Raised].
     assert (Nx:nextOK k (S (S j)) (xCarry (sts (S j))) sts len).
     { intro C. destruct (Raised C) as [B1 R].
       split;[lia|exact (more _ _ _ (proj1 (G (S (S j)) ltac:(lia) ltac:(lia))) R)]. }
     destruct (pass_x k (S j) (callerState n (parents k (S j)) (rD k (S j)) (rR k (S j))) mid w X sts len
        (clock_flexible _ _ _ _) W Out Nx F End) as (s' & Move & Ct).
     destruct (IH (S len) s' ltac:(lia) Ct) as (dst & Path & Done).
     exists dst. exact (conj (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Move Path)) Done). }
 refine (D (S i) 0 c ltac:(lia) _).
 rewrite (parents_above k i K).
 change (callerState n (leaders k i) (profile k i) (amount k i) X (lin3e565_tail.thirdLength (rU k (S i))) [] c).
 rewrite (lin3xw3_low.last_date k (S i) K ltac:(lia)). exact Start.
Qed.
End lin3xz1_pass.
