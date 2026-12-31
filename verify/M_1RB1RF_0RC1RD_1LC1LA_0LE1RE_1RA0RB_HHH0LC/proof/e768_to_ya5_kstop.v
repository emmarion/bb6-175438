(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e488_to_e607_rise e108_to_xv8_fall landing e573_to_e601_four e270_land_to_land b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle
 e110_to_e766_turn e122_to_i44_rear e137_to_e293_walk e20_to_xh4_ser e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift
 e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e445_to_i49_final e450_to_xw2_fold e494_to_h10_route e516_to_e581_gate e556_to_i44_tape e702_to_xd9_head e702_to_xu6_ser e726_to_xu2_inst
 h95_to_xx3_read e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e9_to_e16_pi exi_to_xx3_fit f80_to_xv9_deep h96_to_xt6_three
 v07_to_xw2_touch.
From L3 Require lin3xw8b_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v19_hbot.
(* P/2+8 beyond twice the contact size, for the root's width P. *)
Definition baseH k D := 2*D+4*lin3e35_kap.P0K k+16.
End lin3v19_hbot.

Module lin3xs4_stop.
(* A regular stop reaches date j, either q or q+1. *)
Import lin3e659_bound lin3e255_tick lin3e221_loop lin3b2_rle lin3e699_guard lin3e223_place lin3e705_end lin3e787_stop.
Local Opaque wideMarker upperP lastTurnO.
Import lin3e368_origin.
Import lin3xt6_three.
(* A pair farther down the trail takes one turn away. That turn
   costs PK+3, exactly the width restored by the pair. Thus every
   short stop leaves in the same two cells. *)
Import lin3xt6_core lin3xt6_route lin3e137_cnt.
Import lin3h94_tail lin3h05_origin lin3e227_relay lin3e221_blocks lin3e368_origin.
(* The register's width is measured at the first pair. At either
   origin the first pair determines the reference width. *)
Definition widthAt {c o m} (RT:Route c o m) q :=
 exitW RT (turnsLeftO o m (pairsO o q)) (twoExtra (S (S (countO o q)))).
Definition passAt {c o m} (RT:Route c o m) q : Prop :=
 forall rear src,lin3i39_tail.beforeShiftO o m q (den rear 0inf) src -> reaches c m (leavesAt c m (widthAt RT q)) (den rear) src.
Section Pass.
Variables (c o:bool) (m q:nat) (RT:Route c o m).
Local Notation k := (S m+2).
Local Notation h := (pairsO o q).
Local Notation j := (nextEight (indexO o q+8)).
Local Notation d := (twoExtra (S (S (countO o q)))).
(* The opening of the turn is refused. The token of the last turn covers the
   last gap. It may lose one object there, but only behind a paid turn: behind
   an unpaid one, which is the date q+1 after a full fourth merge, the last
   gap stays full. *)
Theorem first_pass : 2*h+16<=cntA m o -> ~enables k j d -> passAt RT q.
Proof.
 intros Space St rear src (Full & s & x & C & ->).
 assert (K:3<=k) by lia. pose proof (lin3h07_shift.shift_pair o q) as Ej.
 assert (Ei:firstIndex o h-2=indexO o q+8+6) by (rewrite Ej;unfold nextEight;lia).
 pose proof Full as (_ & _ & _ & (En & _)).
 apply (opening_read o m RT h d (bigToken s x-2)%N false rear rear _ Space ltac:(unfold twoExtra;lia));rewrite ?Ei,?Ej.
 - exact En.
 - exact St.
 - exact (carried_open k _ _ s x K Full C).
 - reflexivity.
 - intros V Cap. rewrite <-Ej,<-Ei in *. unfold lin3e526_path.freeLeftO. fold k. cbv zeta. rewrite <-Ei.
   split;[unfold twoExtra;lia|]. exact (conj V (conj Cap eq_refl)).
Qed.
(* The opening of the second half is refused. Its first merge has returned
   the slot and left an older word behind it. *)
Theorem older_pass : 2*h+20<=cntA m o -> stopAt k j d true Opening -> passAt RT q.
Proof.
 intros Space Test rear src Start. pose proof Test as ((One & Two & _) & Bad).
 assert (K:3<=k) by lia. assert (Ea:firstIndex o (S (S h))=j+4) by (rewrite <-(lin3h07_shift.shift_pair o q);unfold firstIndex;lia).
 assert (W:widthAt RT q=exitW RT (turnsLeftO o m (S (S h))+2) (S d-1)).
 { unfold widthAt. rewrite (turns_gap o m h (S (S h)) 2) by lia. reflexivity. }
 destruct (lin3v20_arrive.stop_arrival o m q rear true Opening src ltac:(unfold lin3e223_cycle.fourMore;lia) Test One Start)
   as (mid & Path & (A & s & x & C & _ & After) & Ej).
 unfold lin3e787_after.afterFirst in After. cbv zeta in After. rewrite Ej,<-lin3f01_enter.older_runs in After.
 rewrite W. refine (reaches_after _ _ _ _ _ _ (progress_evstep _ _ _ Path) _).
 assert (Ei:firstIndex o (S (S h))-2=j+2) by lia.
 refine (opening_read o m RT (S (S h)) (S d) (N.of_nat (lin3e220_choice.countM k (j+2) (2+S d)+3)) true _ rear mid
   ltac:(lia) ltac:(lia) _ _ _ _ (fun V _=>lin3h94_placed.slot_trailO o m (S (S h)) (S d) _ _ _ _ ltac:(lia) V After));
 rewrite ?Ei,?Ea.
 - exact Two.
 - exact Bad.
 - exact (returned_open k (j+2) (S d) K Two).
 - eexists. split;[exact (lin3v08_bill.full_price k _ _ j d s x K A C One Two)|exact (lin3h97_link.frozen_view _ _ _)].
Qed.
End Pass.


(* A stop at the date q+1 takes one more turn on the rear X left at q. *)
Definition turned o m q j X Y :=
 if j=?q then Y=X else lin3e672_lean.walks (upperP (S m+2)) (lin3h05_origin.atDateO o (S m+2) j) [] X [] Y.
(* From the tape in front of the shift at the date q every route leads to
   the rear of the date j, whatever the rear. The reference pair belongs
   to that date. *)
Definition leadsTo o m q j := forall c (RT:Route c o m) X Y src,turned o m q j X Y ->
 lin3i39_tail.beforeShiftO o m q (den X 0inf) src -> reaches c m (leavesAt c m (widthAt RT j)) (den Y) src.
(* The last visit at the date j, on every route of either origin. *)
Definition finalVisit o n q j :=
 let d:=root (level n) in let r:=lin3e636_base.before o (level n) in
 q<=j<=S q /\ lin3f27_link.feeBound d r j /\ leadsTo o (S n) q j.
(* The four kinds of level, with the head digit of the register that comes back. *)
Definition kindOf (c o:bool) k : Prop :=
 if c then (if o then k mod 4=1 else k mod 4=2 \/ k mod 4=3) else o=false /\ k mod 4=0.
Theorem route_of c o n : kindOf c o (level n) -> inhabited (Route c o (S n)).
Proof.
 destruct c;[destruct o;[intro M1|intros [M2|M3]]|intros [-> M0]].
 - destruct (lin3i05_law.left_count true n 1 M1) as (Ew & One). exact (inhabits (route_even true (S n) Ew One)).
 - destruct (lin3i05_law.left_count false n 2 M2) as (Ew & Tw). exact (inhabits (route_odd (S n) Ew Tw)).
 - destruct (lin3i05_law.left_count false n 3 M3) as (Ew & Tw). exact (inhabits (route_even false (S n) Ew Tw)).
 - destruct (lin3i05_law.left_count false n 0 M0) as (Ew & One). exact (inhabits (kid_at (S n) Ew One)).
Qed.
End lin3xs4_stop.

Module lin3xu3_back.
Lemma value_zero d r C : lin3e41_tow.LvD d -> lin3e573_order.valueAt d r C 0=lin3e570_row.rowIn d r C.
Proof. intro D. unfold lin3e573_order.valueAt,lin3e530_ledger.passAt. rewrite lin3e567_order.marker_zero by exact (proj1 (proj2 D)). reflexivity. Qed.
End lin3xu3_back.

Module lin3xv7_root.
(* The price of the slot that a row has at an even date. *)
Import lin3e223_place lin3e671_law lin3e774_residue.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Opaque rootDateO lin3e93_sweep.p4.
Local Opaque upperP.
Lemma p4_scale P : (p4 P=scale P)%Z. Proof. rewrite lin3e93_sweep.p4_eq. reflexivity. Qed.

(* The unit g that ends the slot of a row at an even date. With an older
   word it is the train cost of the prices u and v at the two dates before. *)
Definition slotPrice P (u v:Z) (g:N) (b:option N) : Prop := lin3ya4_miss1.unitOK P g b /\ match b with
 | None => True
 | Some _ => g=lin3e271_full.train_cost P u v /\ lin3e722_price.earlyPrice P u /\ lin3e722_price.earlyPrice P v end.
(* At an even date the slot of a row ends in this fee, at the root as in
   every other row. It also pays for the turn. *)
Lemma unit_deep P g : lin3e38_sz.RegSz P -> lin3ya4_miss1.unitOK P g None -> (446*(scale P*scale P)<=Z.of_N g)%Z.
Proof.
 intros R ((L & _) & _). cbn [lin3ya4_miss1.unitFloor] in L. rewrite lin3e724_tok.next_square in L.
 change (4^Z.of_nat P)%Z with (scale P) in L. pose proof (lin3e38_sz.A_big P R) as A. change (4^Z.of_nat P)%Z with (scale P) in A.
 set (w:=(scale P*scale P)%Z) in *. assert (1<=w)%Z by (unfold w;nia). assert (w<=w*w)%Z by nia. lia.
Qed.
Lemma end_enough P g b {u v} : lin3e38_sz.RegSz P -> slotPrice P u v g b -> lin3e776_enough.enoughSlot P g.
Proof.
 intros R (U0 & E). destruct b as [gf|].
 - destruct E as (-> & U & V). exact (lin3e776_enough.fee_enough P u v R (proj1 U) (proj1 V)).
 - pose proof (unit_deep P g R U0). unfold lin3e776_enough.enoughSlot.
   pose proof (lin3e38_sz.n_A P R). pose proof (lin3e38_sz.A_big P R).
   unfold lin3e774_residue.scale in *. nia.
Qed.
End lin3xv7_root.

Module lin3xv7_three.
(* The ladder's row part at a date 0 mod 4. The tape is that of a date 2 mod 4, but the row's older frozen word (size 2P + 3) stands behind, so the pass goes on
   through it and leaves on KV (front FV), growth 4P + 13.
   three_room: the rest of the fee holds the rung's word when the lowered charge A' (= A on rung 0, A - 8 X on rung 1) has 150 A' <= 3999 X. This is so
   on rung 0 up to 399.9 X and for every contact x <= AP on rung 1. *)
Import lin3e9_unit lin3b1_jump lin3e227_upper lin3e774_residue lin3e775_walk.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation bnE := lin3v07_zero.bnE.
Local Opaque tollL AP KR shortCost LpN.
(* the rest of the fee f at a date 0 mod 4 holds the frozen word of rung 0 *)
Theorem three_room P b c y n T : lin3e42_fast.RegA P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c ->
 150*lin3e772_index.chargeAt P y<=3999*scale P ->
 (n=P -> T=lin3e775_seed.lowStart P y) -> lin3xu9_mark.shortStop P n T ->
 lin3xu3_num.pays P n T (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Ch M4 Eb Ec Hi Sk St. pose proof St as (S1 & S2 & S3 & S4 & T4). pose proof (proj1 RA) as R.
 destruct (lin3e722_place.train_band P b c RA M4 Eb Ec) as (Fe & F1 & _). unfold lin3e229_hit.hitCost in Fe.
 set (f:=lin3e271_full.train_cost P b c) in *.
 pose proof (lin3e38_sz.A_big P R) as Bg. pose proof (lin3e38_sz.n_A P R) as NA. pose proof (lin3e38_sz.L_A P R) as LA.
 pose proof (lin3e38_sz.KR_R P R) as KE. pose proof (lin3e38_sz.UK_R P R) as TE. pose proof (lin3e38_lvk.OG_R P R) as OG. pose proof (proj1 R) as P0.
 assert (TE':tollL P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact TE.
 pose proof (lin3xu3_num.need_form P R Ch) as Nd. change (4^Z.of_nat P) with (scale P) in *.
 destruct (lin3xu3_num.back_marks P n T R Ch M4 St) as (_ & Cb & C4 & Cf).
 set (cost:=shortCost (P+(P-n)) n T) in *. set (bn:=Z.of_N (bnE (2*P+2))) in *. set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;(clear - Bg X;lia)).
 assert (Key:15*cost<=1533*(X*X)).
 { rewrite Cf. pose proof (scale_pos n) as N0. destruct (Nat.eq_dec n P) as [En|En].
   - pose proof (Sk En) as Tp. subst n. fold X. unfold lin3e775_seed.lowStart in Tp. fold X in Tp.
     assert (B:X*(100*(-T))<=X*(266*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - Bg Hi LA Tp X;lia)). replace (X*(100*(-T))) with (100*(X*(-T))) in B by ring. replace (X*(266*X)) with (266*(X*X)) in B by ring. clear - B Bg C4 Cf LA NA Nd Tp X XX bn cost;lia.
   - assert (S5:4*scale n<=X) by (unfold X;rewrite <-scaleS;unfold scale;apply Z.pow_le_mono_r;clear - S1 En;lia). set (s:=scale n) in *.
     assert (B:s*(-T)<=s*(8*s)) by (apply Z.mul_le_mono_nonneg_l;(clear - N0 S4 s;lia)). replace (s*(8*s)) with (8*(s*s)) in B by ring.
     assert (B2:(4*s)*(4*s)<=X*X) by (apply Z.mul_le_mono_nonneg;(clear - En N0 S1 S3 S5 X s;lia)). replace ((4*s)*(4*s)) with (16*(s*s)) in B2 by ring. clear - B B2 Bg C4 Cf En Hi NA Nd S1 X XX bn cost s;lia. }
 assert (B0:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;[lia|exact (proj1 Eb)]). pose proof (proj1 Ec) as C0.
 pose proof (N2Z.is_nonneg (bnE (2*P+2))) as Bp. fold bn in Bp.
 assert (Fit:X<=Z.of_N f-4-cost-bn) by (clear - B0 Bg C0 C4 Cf F1 Fe KE Key LA Nd OG P0 S1 S2 TE' X XX bn cost f;lia).
 apply lin3xu3_num.pays_of_room;[lia|exact S1|exact F1|].
 rewrite lin3xv7_root.p4_scale. exact Fit.
Qed.
(* the price band of a rung for a contact in the slot marker *)
End lin3xv7_three.

Module lin3xw3_fall.
(* A register that fell j times, read by the next one.  One statement for every price: the visit has left the labels ls, v and the child (q,n,T) (lin3xu2_core.fallsTo); nothing is asked of the way they were made.
   fallen    : the premises: sizes, the strip j of the price x, the labels at least 4^f + 2, f any floor index (lin3xx3_fit.floorOK)
   fall_facts: the marks fit, the token is 0 mod 4, the bill is at most 274 X^2 and 0 mod 4
   fall_slot : the reading, with the older word, if the rest pays or stands on a rung;   fall_pays : a fee pays *)
Import lin3e20_zone lin3b1_jump lin3e774_residue lin3e775_bill lin3e775_walk lin3xu2_core lin3xu2_row.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 shortCost shortToken LpN.
Definition fallen P f j x ls q n T v : Prop :=
 (RegSz P /\ ChSz P /\ (P mod 4=0)%nat) /\ ((j+f<=P)%nat /\ lin3xx3_fit.floorOK P f) /\
 fallsTo P j x ls q n T v /\ lin3xu9_visit.endSizes P (p4 f+2) (64*p4 (Pnx P)) ls n T v.
Section Fall.
Variables (P f j:nat) (x:Z) (ls:list Z) (q n:nat) (T v:Z).
Hypothesis H : fallen P f j x ls q n T v.
Local Notation marks := (List.map (fun m=>Z.to_N (m-2)) (List.app ls [v])).
Local Notation back g R := (trailRuns (dropped (List.app ls [v]) (shortToken n T)) (shortTape g R q n T)).
Theorem fall_facts :
 length ls=j /\ (1<=n<=P)%nat /\ q=(P-j+(P-n))%nat /\ Forall (lin3xx3_fit.fitF P f) marks /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken n T-2)) /\ rN (Z.to_N (shortToken n T-2))=0%nat /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0 /\
 (n=P -> T=lin3e775_seed.lowStart P (lowered P j x)) /\ lin3xu9_mark.shortStop P n T.
Proof.
 destruct H as ((Rg & Ch & M4) & (J2 & Fo) & (Len & _ & _ & N & Q & _ & Sk) & St & _ & All).
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 rewrite <-lowered_seed in Sk.
 destruct (lin3xu3_num.back_marks P n T Rg Ch M4 St) as ((R0 & Tk) & Cb & C4 & _).
 split;[exact Len|]. split;[exact N|]. split;[lia|]. split;[|split;[unfold lin3xx3_fit.fitF;lia|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact Sk|exact St]]]]]].
 rewrite Forall_map. eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xx3_fit.fitF. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg f);lia). lia.
Qed.
Local Notation rest g := (Z.to_N (Z.of_N g-4-shortCost q n T)).
Local Open Scope nat_scope.
(* The j+1 labels and the word together occupy 2P+3 places, so the one law of markers and a word reads them, with the older word if there is one. *)
Theorem fall_slot g b : lin3xt2_read.wordAt P (rN g) b ->
 (forall side,lin3xw8b_num.room_side side P (q+n+2) (rest g) (rN g) \/ j=0 /\ b<>None /\ lin3xw8b_num.rungB side P (rest g)) ->
 lin3ya4_miss1.visitRead P (fun R=>back g (runsB P b R)) (fun _=>lin3ya4_miss1.wordFront lin3f27_link.F1 b).
Proof.
 intros W Ready fr x0 X01. destruct fall_facts as (Len & N & Q & All & Tk & T0 & _). destruct H as (_ & (J2 & Fo) & _).
 unfold dropped,shortTape. assert (Lw:length (List.app ls [v])=S j) by (rewrite length_app;cbn [length];lia).
 destruct (List.app ls [v]) as [|w ws];[discriminate|]. cbn [List.map length] in *. replace (q+n+3) with (S (q+n+2)) by lia.
 refine (lin3xw8b_read.word_behind fr x0 P f _ _ (q+n+2) _ _ _ b X01 Fo All Tk T0 ltac:(lia) ltac:(cbn [length];rewrite length_map;lia) W _).
 intro side. destruct (Ready side) as [R|(Z0 & R)];[left;exact R|right;split;[lia|exact R]].
Qed.
(* The fee of a slot pays for the word unless an older word waits and the price is near the end of strip 0. *)
Lemma fall_pays g b {u w} side : lin3e42_fast.RegA P -> lin3xv7_root.slotPrice P u w g b ->
 (b<>None -> (150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P)%Z) -> lin3xw8b_num.room_side side P (q+n+2) (rest g) (rN g).
Proof.
 intros RA End Bound. pose proof H as ((Rg & Ch & M4) & (_ & Fo) & _).
 destruct End as (U0 & Eg). pose proof U0 as ((_ & Gu) & Se).
 destruct fall_facts as (_ & N & Q & _ & _ & _ & Cb & _ & Sk & St). pose proof St as (_ & _ & Neg & _).
 refine (lin3xx3_fit.paid_side side P f q n T g _ Fo ltac:(lia) ltac:(lia) Gu _).
 destruct b as [gf|];cbn [lin3xt2_read.wordAt] in Se.
 - rewrite (proj1 Se). destruct Eg as (-> & Eu & Ew). exact (lin3xv7_three.three_room P u w _ n T RA Ch M4 Eu Ew (Bound ltac:(discriminate)) Sk St).
 - rewrite Se. exact (lin3xu3_num.rest_ok P n T g Rg Ch (proj2 N) (lin3xv7_root.unit_deep P g Rg U0) Se (proj2 Cb)).
Qed.
End Fall.
End lin3xw3_fall.

Module lin3xw4_visit.
(* What a row brings to a deep turn (lin3xu2_row.strip_turn, train_turn): the climber passes its markers and meets the slot marker, or lands
   behind it at size P - 1. Any row, no level. Above AP this asks only for x <= 9 X. The window keeps x from the values just above AP, for which there is no landing at size P - 1 (high_band). *)
Import lin3e41_tow lin3e318_three lin3e525_tick lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e665_align
 lin3e227_upper lin3e9_unit lin3e695_edge.
Local Notation highScan := lin3xu2_row.highScan.
Local Transparent valueAt.
Lemma row_floor d r u : viable d r -> (0<=rowIn d r u+Z.of_N (bOf (S (dP d)) 0))%Z.
Proof.
 intro V. pose proof (lin3e669_align.floor_value d r u 0 V ltac:(lia)) as A0.
 rewrite (lin3xu3_back.value_zero d r u (proj1 V)) in A0.
 pose proof (proj1 (proj2 (proj2 (proj1 V)))) as LO. lia.
Qed.
Section Any.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Top : (x<tollL P)%Z.
Lemma half : h<=u. Proof. pose proof (Nat.Div0.mul_div_le u 2). lia. Qed.
Lemma mark_half : wideMarker d r u=h.
Proof.
 destruct (lin3e664_prefix.usable d r u V) as (M & _). destruct (lt_dec (wideMarker d r u) h) as [J|J];[|lia].
 pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as W. change (tollL P<=x)%Z in W. lia.
Qed.
End Any.
Local Notation UKg := lin3e108_end.UKg.
(* The rest AP + 2 - x - x mod 4 is T + q mZ with 3P+1 <= T and 7 T <= 2 mZ. Above AP it is at most 1, so q < 0 and x is at least 7P above AP. *)
Lemma high_band P h c x : lin3e38_sz.RegSz P -> lin3e108_end.window P h c -> (x mod lin3e9_inv.mZ h=c)%Z -> (AP P<x<=9*4^Z.of_nat P)%Z ->
 (x<tollL P /\ 6<=x-tollL P+tollL (P-1)<=AP (P-1))%Z.
Proof.
 intros R (T & _ & (_ & [T3 _] & _) & T16 & [e E]) C [Lo Hi]. pose proof (proj1 R) as Big.
 destruct (lin3e108_end.window_rest P h c x C) as [q Q]. pose proof (Z.mod_pos_bound x 4 ltac:(lia)) as X4.
 assert (Far:(2*AP P+5*T<=2*x+2)%Z).
 { destruct (Z_lt_le_dec (e+q) 0) as [N|N].
   - pose proof (Z.mul_le_mono_nonneg_r (e+q) (-1) (lin3e9_inv.mZ h) ltac:(clear - T3 T16;lia) ltac:(clear - N;lia)). clear - Q E X4 T16 H. lia.
   - pose proof (Z.mul_nonneg_nonneg (e+q) (lin3e9_inv.mZ h) N ltac:(clear - T3 T16;lia)). clear - Q E X4 T3 Lo H Big. lia. }
 pose proof (lin3h78_wide.toll_form _ R) as U. pose proof (lin3h78_wide.ap_form _ R) as A.
 pose proof (lin3e108_end.AP_UKg (P-1) ltac:(clear - Big;lia)) as V.
 pose proof (lin3e9_inv.AP_closed (P-1) ltac:(clear - Big;lia)) as F. pose proof (lin3e35_cst.kapG_le 3 (P-1)) as Kp.
 rewrite <-(lin3e35_kap.kap_kapG (P-1)) in Kp. pose proof (lin3e35_hcr.pow4_L (P-1)) as L. replace (S (P-1)) with P in L by (clear - Big;lia).
 clear - Far T3 T16 X4 Hi U A V F Kp L Big. split;[|split];lia.
Qed.
(* The same high contact occurs in the middle rows and at an odd
   root. The root has one more marker, so keep the count explicit. *)
Lemma high_scan d r u h :
 let P:=dP d in let x:=valueAt d r u h in let a:=rowIn d r u in let rs:=saved d r u h in
 viable d r -> rapid d -> h<=u -> lin3e316_wide.wide d -> dh d<=P-1 ->
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP P)%Z ->
 Lands P (valueAt d r u i)) ->
 (x mod lin3e9_inv.mZ (dh d)=dc d)%Z -> (AP P<x<=9*4^Z.of_nat P)%Z ->
 highScan P (dlo d) a rs.
Proof.
 intros P x a rs V Rap H W Hw Paid Dig Pr. destruct W as [Sz W]. destruct (high_band P _ _ x Sz W Dig Pr) as (Pr2 & Lo & Hi). destruct Pr as [Pr1 _].
 pose proof (before_toll d r u h V Rap H Pr2) as Now.
 destruct (lin3e669_scan.scan_prefix d r u h h V H (le_n _) Now Paid) as (Gap & B & Pd).
 destruct (lin3e675_drop.saved_next d r u h (proj1 V) H) as [LP RL]. pose proof (proj1 (proj2 V)) as Rg.
 pose proof (proj1 Rg) as Big. fold P in Rg,Big.
 pose proof (proj1 (lin3e672_budget.two_landings P Rg)) as AP0.
 unfold highScan,lin3xu2_row.highScan. fold a rs P x in LP,RL |- *. rewrite LP,RL.
 split;[exact Rg|]. split;[exact Gap|]. split;[exact B|]. split;[exact Pd|].
 split;[lia|].
 replace (UKg (P-1)-UKg P+x)%Z with (x-UKg P+UKg (P-1))%Z by ring.
 apply (lin3e108_end.window_lands P (P-1) (dh d) (dc d) x W);[lia|exact Hw|exact Dig|]. lia.
Qed.
(* If the last price of the walk is at most AP, all its prices lie
   between the floor and AP, and each lands. *)
Theorem short_scan d r u : viable d r -> durable d r u -> (valueAt d r u (u/2)<=AP (dP d))%Z ->
 lin3e525_tick.shortScan (dP d) (dlo d) (rowIn d r u) (saved d r u (u/2)).
Proof.
 intros V Long Cap. exact (lin3e669_scan.scan_core d r u (u/2) V (half u)
   (fun i=>Long u i (le_n _)) Cap).
Qed.
End lin3xw4_visit.

Module lin3xw4_num.
(* The numbers and the reading of the tape that a fall down strip j leaves, X = 4^P.
   strip_price  : on a positive strip the lowered charge satisfies 15 A <= 382 X.
   strip_fallen : the visit leaves a fallen register (lin3xw3_fall.fallen), for any floor f. *)
(* the price of a strip, in X *)
Import lin3e20_zone lin3e774_residue lin3xu2_core lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lin3e93_sweep.p4.
Lemma strip_price P i x : (S (S i)<=S P)%nat -> onStrip P (S i) x -> 15*chargeAt P (lowered P (S i) x)<=382*scale P.
Proof.
 intros J [_ Hi]. rewrite (raise_last (S i) P ltac:(lia)),Z.add_assoc,<-lowered_seed,scaleS in Hi.
 pose proof (lin3xu9_mark.scale_mono (P-S i) (P-1) ltac:(lia)).
 assert (E:scale P=4*scale (P-1)) by (rewrite <-scaleS;f_equal;lia).
 unfold lin3e775_seed.lowStart in Hi. lia.
Qed.
Local Open Scope nat_scope.
Section Strip.
Variables (far:bool) (P f h j:nat) (x:Z).
Hypothesis RA : lin3e42_fast.RegA P.
Hypothesis M4 : P mod 4=0.
Hypothesis H2 : 2<=h.
Hypothesis J : h+j<P.
Hypothesis J1 : far=true -> 1<=j.
Hypothesis J2 : j+f<=P.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis W : apart P h x.
Hypothesis Sl : lin3xu2_row.contactOf far P x.
Hypothesis On : onStrip P j x.
Lemma strip_fallen : let '(ws,(q,n,T,v)):=lin3xu2_row.stripFall far P j x in lin3xw3_fall.fallen P f j x ws q n T v.
Proof.
 assert (Pre:(RegSz P /\ ChSz P /\ P mod 4=0) /\ (j+f<=P /\ lin3xx3_fit.floorOK P f)) by
   exact (conj (conj (proj1 RA) (conj (proj1 (proj2 RA)) M4)) (conj J2 Fo)).
 assert (B:j+f<=P<=Pnx P) by (unfold Pnx;lia).
 destruct far;cbn [lin3xu2_row.contactOf lin3xu2_row.stripFall] in *.
 - destruct j as [|i];[specialize (J1 eq_refl);lia|]. destruct Sl as (a & b & G & S0). cbn [Nat.pred].
   pose proof (lin3xu9_visit.high_visit P h x a b G i f (Pnx P) (proj1 RA) H2 J W S0 On B) as Vis.
   destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & Sizes).
   exact (conj (proj1 Pre) (conj (proj2 Pre) (conj Fl Sizes))).
 - destruct Sl as (G & a & b & S0).
   pose proof (lin3xu9_visit.slot_visit P h x a b G j f (Pnx P) (proj1 RA) H2 J W S0 On B) as Vis.
   destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & Sizes).
   exact (conj (proj1 Pre) (conj (proj2 Pre) (conj Fl Sizes))).
Qed.
End Strip.
End lin3xw4_num.

Module lin3x93_route.
Import lin3e38_sz lin3e229_hit.
Theorem hit_bandE P b c x : RegSz P ->
 (0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P -> b<=x ->
 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 4*Z.of_nat (2*S P+2)+8<=hitY P b c x /\ 15*hitY P b c x+16<=44*4^Z.of_nat (2*S P+2))%Z.
Proof.
 intros Reg B0 B1 C0 C1 O X. pose proof (A_big _ Reg). pose proof (n_A _ Reg).
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^4)%Z with 256%Z. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (2*Z.of_nat P+4)%Z by lia.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (0<=A*(x-b))%Z by (apply Z.mul_nonneg_nonneg;lia).
 assert (0<=A*b)%Z by (apply Z.mul_nonneg_nonneg;lia).
 replace (A*(32+128*(x-b)))%Z with (32*A+128*(A*(x-b)))%Z by ring.
 assert (A*(x-b)=A*x-A*b)%Z by ring.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) X) as X1.
 replace (A*(15*(12*Z.of_nat P+16+4*x)))%Z with (180*(A*Z.of_nat P)+240*A+60*(A*x))%Z in X1 by ring.
 replace (A*(352*A))%Z with (352*(A*A))%Z in X1 by ring.
 assert (0<=A*Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;lia).
 split;lia.
Qed.
End lin3x93_route.

Module lin3xx7_slot.
(* The final price can exceed the row ceiling. Its charge still bounds
   the hit in the interval of the child law. *)
Import lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e572_short lin3e573_order lin3e573_land
 lin3e526_child lin3e772_index.
Local Opaque rowPrice rowFund capital.
Lemma wide_slot d r t u :
 let P:=dP d in let x:=rowPrice d r u in
 RegA P -> (0<=capital d r)%Z -> u=t+3 ->
 (forall v,1<=v<u -> rowFund d r v) ->
 (15*chargeAt P x<=352*4^Z.of_nat P)%Z ->
 slotReady P x (feeAt d r t).
Proof.
 intros P x R C E F Ch. unfold x in *. subst u.
 pose proof (F (S t) ltac:(lia)) as B. pose proof (F (S (S t)) ltac:(lia)) as D.
 destruct (price_cap _ _ _ B) as [B0 B1]. destruct (price_cap _ _ _ D) as [D0 D1].
 pose proof (row_order d r (S t) (t+3) (proj1 B) C ltac:(lia)) as O.
 destruct (lin3x93_route.hit_bandE P _ _ _ (proj1 R) B0 B1 D0 D1 O Ch) as [L H].
 unfold slotReady,feeAt. rewrite (price_hit d r (S t) _ R B D). cbv zeta. unfold P in *. lia.
Qed.
End lin3xx7_slot.
