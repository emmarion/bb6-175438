(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget
 e26_to_e485_digits e27_to_xv8_fall e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e772_index e39_to_e365_tight
 e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e522_to_e566_weight
 e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four e708_to_x04_series
 e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e774_to_xf2_cut
 e775_law_to_law e775_to_xu2_fall e83_to_e89_tokj e84_to_e714_step ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core exv_to_exv_rows exv_to_xy0_read
 exw_to_xz3_num f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i04_to_x47_face i12_to_w12_guards
 i24_to_x05_three w22_to_xh1_guard x11_to_xv9_layers x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod xs7_to_xw4_visit
 xv4_to_ya4_high0 xv7_to_ya4_miss1 xv9_to_xw4b_read xv9_to_xx3_high xx3_to_xz3_train xy6_to_ze2_read xz1_saved_to_strip xz1_to_zg_row.
From L3 Require lin3xz0_layer.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xz3_band.
(* The even band AP .. 8.67 X of any row: one law without an exception. The row is an argument (d, r), with its date x and a last date m.
   bandRow : the premises: the row and its date, no last date, no marker before one. Beyond lin3xw4_link.deepDate it asks lin3xz3_num.adicAt on the
   price; it does not ask a strip, a landing or a depth.
   bandSlot, bandFront : the tape left in the slot and the exit front, by name (bandBack f, f = the polynomial floor).
   band_slot : slotRead at every margin (pinch, fold, line); band_child : slot0 at every margin (child); band_turn, band_visit : the visit, x < m;
   band_layers, band_walk : S x < m and the marker before m.
   strip_at, lin3xz3_deep.deep_facts (15 A <= 512 X: a strip S n with S n + f <= P) and fall_nums (above: a whole train after P - f drops): the cascade
   numbers by themselves. *)
(* the strip of a price on S 1 .. S N, by search *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Notation scale := lin3e774_residue.scale.
Local Notation rN := lin3e105_skel.rN.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation slotRead := lin3xx7_law.slotRead.
Local Notation slot0 := lin3xy6_law.slot0.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Fixpoint pick P (y:Z) (N:nat) : nat := match N with 0 => 0 | S M => if Z.leb (8*scale P) (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S M)))) then pick P y M else S M end.
Lemma pick_on P y N : (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P 1)<8*scale P)%Z -> (8*scale P<=15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S N))))%Z -> pick P y N<=N /\ lin3xu2_core.onStrip P (S (pick P y N)) y.
Proof.
 intro Lo. induction N as [|N IH];intro Hi.
 - split;[apply le_n|exact (conj Lo Hi)].
 - cbn [pick]. destruct (Z.leb_spec (8*scale P) (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S N))))) as [A|A].
   + destruct (IH A) as (L & O). split;[lia|exact O].
   + split;[lia|exact (conj A Hi)].
Qed.
(* The named tape and front.  low side: 15 A <= 512 X *)
Definition lowSide P (y:Z) : bool := Z.leb (15*lin3e772_index.chargeAt P y) (512*scale P).
Definition bandBack (f P:nat) (y:Z) (g:N) (R:list run) : list run := if lowSide P y then lin3xu2_row.highBack P (pick P y (P-f-1)) y g R else lin3xu2_row.leanBack P (P-f-1) y g R.
Definition bandFront P (y:Z) (x:nat) : lin3f27_link.front := if lowSide P y then lin3xw4_link.deepFront x else lin3xw4b_link.trainFront x.
Definition bandSlot (f:nat) d r (x:nat) : list run->list run := lin3xw4_visit.deepSlot (bandBack f) d (lin3e570_row.rowPrice d r x) (lin3e729_caller.returnFields d r x).
(* The premises: no last date *)
Definition bandRow d r (x i f:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\
 (dM d<y)%Z /\ (AP P<y)%Z /\ (100*y<867*X)%Z /\
 (x mod 2=0 /\ 2<=dh d /\ dh d<f /\ lin3xu2_seed.windowed P (dh d) y /\ lin3xz3_num.adicAt P f y) /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)).
Section Band.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : bandRow d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma ready m : lin3e729_row.readyRow d r i x m.
Proof. pose proof H as (_ & _ & _ & Rd & _). intros _. exact (Rd (Nat.lt_succ_diag_r x)). Qed.
Lemma even : lin3xw4_even.evenRow d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A6 & A7 & A8 & A9 & (Ev & _) & Ea). pose proof (lin3xw4_even.ap_pos _ (proj1 A1)) as Ap. do 6 (split;[assumption|]). split;[lia|]. split;[|exact (conj Ev Ea)]. assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;lia). lia. Qed.
Lemma half_le : x/2<=x. Proof. exact (lin3xw4_even.half_le x). Qed.
Lemma forms : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof. exact (lin3xw4_even.forms d r x i even). Qed.
Lemma marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof. exact (lin3xw4_even.marks d r x i even j). Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof. exact (lin3xw4_even.old_intact d r x i even). Qed.
Lemma adic : lin3xz3_num.adicAt P f y. Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Ad) & _). exact Ad. Qed.
(* the sliver above AP is empty *)
Lemma over : (8*4^Z.of_nat P+11*Z.of_nat P+95<=y)%Z.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & A & _). pose proof forms as (Fa & _). pose proof (lin3xz3_num.sliver_empty P f y adic) as N. lia. Qed.
Lemma land : lin3xw4_visit.landing P y.
Proof. pose proof H as (RA & _ & _ & _ & _ & _ & _ & A & _). pose proof forms as (_ & _ & S0). exact (lin3xw4_row.landing_of P y (proj1 RA) over ltac:(lia)). Qed.
Lemma half_f : 2*f<=P /\ 128<=f.
Proof. destruct (proj1 adic) as (_ & Fl1 & Fl2 & _). pose proof (Nat.div_mod_eq P 2). lia. Qed.
Lemma high_slot : exists a b G,lin3xu2_core.highSlot P y a b G.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & _) & _). pose proof half_f. exact (lin3xw4_even.high_slot d r x i even ltac:(lia) land). Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
Definition feeOK (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => (446*(scale P*scale P)<=Z.of_N g)%Z /\ rN g=3
 | Some gf => (exists b0 c0,g=lin3e271_full.train_cost P b0 c0 /\ lin3e722_price.earlyPrice P b0 /\ lin3e722_price.earlyPrice P c0) /\ rN g=1 /\ (scale P<=Z.of_N g)%Z /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Theorem slot_fee : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ feeOK g b /\ match b with None => 2 | Some _ => 0 end=x mod 4.
Proof. exact (lin3xw4_even.slot_fee d r x i even). Qed.
(* One form of reading for both registers: head digit x0 = 1 is StepM (slotRead), x0 = 0 is StepOKL (slot0) *)
Local Notation p4 := lin3e93_sweep.p4.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation margin := lin3e714_reserve.margin.
Local Notation chargeAt := lin3e772_index.chargeAt.
Definition endAt (x0:nat) mg (fr:lin3f27_link.front) q e : Prop := match fr with
 | lin3f27_link.F1 => margin (mg+1) (p4 (Pnx P)) K1 (1-x0) q 3 e | lin3f27_link.FV => margin (mg+1) (p4 (Pnx P)) KV x0 q 3 e | lin3f27_link.FE => False end.
Definition reads (x0:nat) mg fr (S0:list run->list run) : Prop := exists gr,gr<=4*P+13 /\ 1<=gr /\ forall q s,Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+(4*P+13)<=limit P -> lin3xu3_core.frontX x0 mg P q s ->
 exists o l e,StepX x0 s o l e /\ endAt x0 mg fr (q+gr) e /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Lemma reads_one mg fr S0 : reads 1 mg fr S0 -> slotRead P mg fr S0.
Proof.
 intros (gr & G1 & G0 & A). exists gr. split;[exact G1|]. split;[exact G0|]. intros q s Q1 Q2 Fr. destruct (A q s Q1 ltac:(lia) Fr) as (o & l & e & S1 & M & D). exists o,l,e. split;[exact S1|]. split;[|exact D].
 destruct fr;[contradiction M|exact M|exact M].
Qed.
Lemma reads_zero mg fr S0 : reads 0 mg fr S0 -> exists gr,gr<=4*P+13 /\ slot0 gr (4*P+13) P mg fr S0.
Proof.
 intros (gr & G1 & G0 & A). exists gr. split;[exact G1|]. intros q s Q1 Q2 Fr. destruct (A q s Q1 Q2 (or_introl Fr)) as (o & l & e & S1 & M & D). exists o,l,e. split;[exact S1|]. split;[|exact D].
 destruct fr;[contradiction M|exact M|exact M].
Qed.
Local Notation slotB back := (lin3xw4_visit.deepSlot back d y (lin3e729_caller.returnFields d r x)).
(* ---- up to 512 X = 15 A : a strip *)
Lemma strip_at : (15*chargeAt P y<=512*scale P)%Z -> S (pick P y (P-f-1))+f<=P /\ lin3xu2_core.onStrip P (S (pick P y (P-f-1))) y.
Proof.
 intro Up. destruct half_f as (F2 & F1). pose proof (lin3e774_residue.scale_pos f) as F0. pose proof forms as (_ & _ & S0). pose proof over as Ov.
 pose proof (lin3xz3_num.below_empty P f y adic) as N. change (4^Z.of_nat P)%Z with (scale P) in *.
 destruct (pick_on P y (P-f-1)) as (N1 & O).
 - cbn [lin3xu2_seed.raise]. rewrite lin3e774_residue.scaleS. unfold lin3e775_seed.lowStart,chargeAt. lia.
 - pose proof (lin3xu2_seed.raise_closed (S (S (P-f-1))) P ltac:(lia)) as C. replace (S P-S (S (P-f-1))) with f in C by lia. rewrite lin3e774_residue.scaleS in C.
   unfold lin3e775_seed.lowStart. lia.
 - split;[lia|exact O].
Qed.
Lemma strip_reads n x0 mg : x0<=1 -> S n+f<=P -> lin3xu2_core.onStrip P (S n) y -> rOK mg -> rOK (mg+1) -> reads x0 mg (lin3xw4_link.deepFront x) (slotB (fun P=>lin3xu2_row.highBack P n)).
Proof.
 intros X01 Nf On R0 R1. destruct slot_fee as (js & g & b & F & _ & (Gu & Fe) & Em). pose proof high_slot as Hs. pose proof row_mod as X3.
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _). pose proof RA as (Rg & Ch & _). pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 adic) as Fo. pose proof (proj1 Rg) as Big. destruct half_f as (F2 & F1).
 assert (J:dh d+S n<P) by lia.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F. unfold lin3xw4_link.deepFront.
 destruct b as [gf|];rewrite <-Em.
 - destruct Fe as ((b0 & c0 & Eg & Eb & Ec) & _ & _ & Pb & Rb).
   assert (Rm:lin3xw4_num.roomFor P n y g 1) by (rewrite Eg;exact (lin3xz3_deep.room_zero P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On b0 c0 RA Eb Ec)).
   exists (4*P+13). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr.
   destruct (lin3xz3_deep.deep_read P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On x0 mg g 1 q s X01 ltac:(clear;lia) Gu Rm R0 R1 Q1 ltac:(clear - Q2;lia) Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   destruct (lin3xu3_core.lone_word (mg+1) P (1-x0) (q+2*P+6+x0) e1 gf ltac:(clear;lia) ltac:(unfold rOK in R1;(clear - R1;lia)) ltac:(clear - Big;lia) D4 Ch ltac:(unfold Pnx in Q1;(clear - Big Q1;lia)) ltac:(clear - Big Q2 X01;lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x0 _ _ _ It))|]. split.
   + unfold endAt. replace (1-(1-x0)) with x0 in End by (clear - X01;lia). replace (q+(4*P+13)) with (q+2*P+6+x0+(1-x0)+(2*P+3)+3) by lia. exact End.
   + intro R. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct Fe as (Fl & Fr3).
   assert (Rm:lin3xw4_num.roomFor P n y g 3) by exact (lin3xz3_deep.room_two P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On g Fl Gu Fr3).
   exists (2*P+6+x0). split;[(clear - Big X01;lia)|]. split;[lia|]. intros q s Q1 Q2 Fr.
   destruct (lin3xz3_deep.deep_read P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On x0 mg g 3 q s X01 ltac:(lia) Gu Rm R0 R1 Q1 ltac:(lia) Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   exists o1,l1,e1. split;[exact S1|]. split;[unfold endAt;replace (q+(2*P+6+x0)) with (q+2*P+6+x0) by lia;exact M1|exact D1].
Qed.
(* ---- above it : the whole train, after P - f drops *)
Lemma price_nine : (0<=y<=9*scale P)%Z.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & A & _). pose proof forms as (_ & _ & S0). pose proof over as Ov. change (4^Z.of_nat P)%Z with (scale P) in *. lia. Qed.
Lemma fam_at : lin3xu9_cast.fam lin3e774_land.good P (dh d) y.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & W & _) & _). exact (lin3xu9_cast.fam_windowed P (dh d) y W). Qed.
Lemma falls : (512*scale P<15*chargeAt P y)%Z -> lin3xx3_deep.deepFall P f y.
Proof.
 intro Hi. assert (Dc:lin3xx3_deep.deepFall P f y \/ ~lin3xx3_deep.deepFall P f y).
 { unfold lin3xx3_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P-f-1) y) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q)+6+scale f) 0) as [Y|Y];[left|right];exact Y. }
 destruct Dc as [D|D];[exact D|exfalso]. destruct high_slot as (a & b & G & Sl). destruct half_f as (F2 & F1).
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _). 
 destruct (lin3xx3_deep.deep_window P f (dh d) y a b G (proj1 adic) (proj1 RA) (proj1 (proj2 Pl)) H2 ltac:(lia) fam_at Sl Hi price_nine D) as (t & T & Wi).
 refine (lin3xz3_num.above_empty P f y adic t T _ Wi). change (4^Z.of_nat P)%Z with (scale P). lia.
Qed.
Lemma fall_nums : (512*scale P<15*chargeAt P y)%Z -> let '(ws,(q,n,T,v)):=lin3xu2_core.cascadeH P (P-f-1) y in
 length (lin3xu2_core.sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (lin3b1_jump.LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (lin3b1_jump.LpN q)-6) mod 4=2)%Z /\ lin3xu2_core.fellAll q T.
Proof.
 intro Hi. destruct high_slot as (a & b & G & Sl). destruct half_f as (F2 & F1). pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _).
 exact (lin3xx3_deep.deep_numbers P f (dh d) y a b G (proj1 adic) (proj1 RA) (proj1 (proj2 Pl)) H2 ltac:(lia) fam_at Sl Hi price_nine (falls Hi)).
Qed.
Lemma train_reads x0 mg : x0<=1 -> (512*scale P<15*chargeAt P y)%Z -> rOK mg -> rOK (mg+1) -> reads x0 mg (lin3xw4b_link.trainFront x) (slotB (fun P0=>lin3xu2_row.leanBack P0 (P0-f-1))).
Proof.
 intros X01 Hi R0 R1. destruct slot_fee as (js & g & b & F & _ & (Gu & Fe) & Em). pose proof (fall_nums Hi) as Nm.
 pose proof H as (RA & Pl & _). pose proof RA as (Rg & Ch & _). pose proof (proj1 adic) as Fo. pose proof (proj1 Rg) as Big. destruct half_f as (F2 & F1). pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 destruct (lin3xu2_core.cascadeH P (P-f-1) y) as [ws [[[q0 n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (lin3e774_residue.scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - Bg Big F2 Gu Pn Rm;nia)).
 pose proof (lin3xu9_mark.scale_mono f P ltac:(clear - Big F2;lia)) as Hh. pose proof (lin3e774_residue.scale_pos f) as H1.
 assert (Hs:p4 f=scale f) by apply lin3xv7_root.p4_scale.
 assert (Sx:Z.to_N (Z.of_nat (6*lin3k_phi.Lp q0+2)-2)=lin3e525_tick.sixGap q0) by (rewrite <-lin3xe3_bottom.six_as;lia).
 assert (Fit:Forall (fitF P f) (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))).
 { unfold lin3xu2_row.dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xx3_fit.fitF,lin3xu2_core.sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite lin3e774_residue.scaleS in LP. clear - Bg Hh Hs LP Pn Sq;lia.
     + eapply Forall_impl;[|exact All]. intros z Hz. cbv beta in Hz. unfold lin3xx3_fit.fitF. lia.
   - constructor;[|constructor]. rewrite Sx. exact (lin3xx3_read.six_fit P f q0 Fo ltac:(lia) ltac:(lia)). }
 assert (Le:forall b0,lin3exi_bottom.endRes b0 (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))=2).
 { intro b0. unfold lin3xu2_row.dropped. rewrite lin3exi_bottom.endRes_snoc,Sx. exact (lin3e111_int.six_res q0). }
 assert (Ln:length (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))=P-f+2) by (unfold lin3xu2_row.dropped;rewrite length_app,length_map,length_app;cbn [length] in *;(clear - Big F2 Len;lia)).
 set (ds:=lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (lin3b1_jump.LpN q0)-6)).
 assert (Rf:fitF P f r0) by (unfold lin3xx3_fit.fitF,r0;rewrite Hs,Pn;clear - Rb Sq H1 X1;lia).
 assert (Rz:(0<= -T-8*Z.of_N (lin3b1_jump.LpN q0)-6)%Z) by (clear - Rb H1;lia).
 assert (Fg:fitF P f g).
 { unfold lin3xx3_fit.fitF. split;[|exact Gu]. rewrite Hs. destruct b as [gf|];[destruct Fe as (_ & _ & A & _)|destruct Fe as (A & _)];clear - A Hh Sq X1;lia. }
 assert (Sh:forall Y,lin3xu2_row.leanBack P (P-f-1) y g Y=trailRuns (g0::gs) (runsA q0 (Some r0) (runsA n (Some g) Y))) by (intro Y;unfold lin3xu2_row.leanBack;rewrite Ec;fold ds;rewrite Ed;reflexivity).
 pose proof (fun q s=>lin3xz3_train.two_trains x0 P f X01 Fo q0 n g0 gs r0 g mg q s Fit Le ltac:(clear - Big F1 F2 N Q;lia) ltac:(clear - N;lia) ltac:(clear - Big F2 Ln Q;lia) Rf (lin3xv9_fall.mod4_two _ Rz Rm) Fg R0 R1) as Rd.
 unfold lin3xw4b_link.trainFront. destruct b as [gf|];rewrite <-Em.
 - destruct Fe as (_ & Rm1 & _ & Pb & Rb3). exists (4*P+10+x0). split;[lia|]. split;[(clear - Big;lia)|]. intros q s Q1 Q2 Fr. destruct (Rd q s Q1 ltac:(clear - Q2;lia) Fr) as (o & l & e & Run & Mg & D). rewrite Rm1 in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   destruct (lin3ya4_miss1.older_word x0 P X01 ltac:(clear - Big;lia) gf (mg+1) (q+2*P+7) e Ch Pb Rb3 R1 ltac:(unfold Pnx in Q1;(clear - Big Q1;lia)) ltac:(unfold lin3e723_train.wideEnough;(clear - Big F2 L2 Q1 Q2;lia)) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ Run Run2)|]. split.
   + unfold endAt. replace (q+(4*P+10+x0)) with (q+2*P+7+(2*P+3+x0)) by lia. exact M2.
   + intro Y. rewrite Sh,D,D2. reflexivity.
 - destruct Fe as (_ & Rs). exists (2*P+7). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr. destruct (Rd q s Q1 ltac:(lia) Fr) as (o & l & e & Run & Mg & D). rewrite Rs in Mg.
   exists o,l,e. split;[exact Run|]. split;[unfold endAt;replace (q+(2*P+7)) with (q+2*P+7) by lia;exact Mg|intro Y;rewrite Sh;exact (D Y)].
Qed.
(* The law of the band.  band_visit asks x < m only; band_layers and band_walk ask the marker before m and S x < m *)
Theorem band_reads x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> reads x0 mg (bandFront P y x) (bandSlot f d r x).
Proof.
 intros X01 R0 R1. unfold bandFront. destruct (lowSide P y) eqn:Sd;pose proof Sd as Sd';unfold lowSide in Sd'.
 - apply Z.leb_le in Sd'. destruct (strip_at Sd') as (Nf & On). destruct (strip_reads _ x0 mg X01 Nf On R0 R1) as (gr & G1 & G0 & A). exists gr. split;[exact G1|]. split;[exact G0|].
   intros q s Q1 Q2 Fr. destruct (A q s Q1 Q2 Fr) as (o & l & e & B1 & B2 & B3). exists o,l,e. split;[exact B1|]. split;[exact B2|]. intro R. rewrite <-B3. unfold bandSlot,lin3xw4_visit.deepSlot,bandBack. cbv zeta. rewrite Sd. reflexivity.
 - apply Z.leb_gt in Sd'. destruct (train_reads x0 mg X01 Sd' R0 R1) as (gr & G1 & G0 & A). exists gr. split;[exact G1|]. split;[exact G0|].
   intros q s Q1 Q2 Fr. destruct (A q s Q1 Q2 Fr) as (o & l & e & B1 & B2 & B3). exists o,l,e. split;[exact B1|]. split;[exact B2|]. intro R. rewrite <-B3. unfold bandSlot,lin3xw4_visit.deepSlot,bandBack. cbv zeta. rewrite Sd. reflexivity.
Qed.
Theorem band_slot mg : rOK mg -> rOK (mg+1) -> slotRead P mg (bandFront P y x) (bandSlot f d r x).
Proof. intros R0 R1. exact (reads_one _ _ _ (band_reads 1 mg (le_n _) R0 R1)). Qed.
Theorem band_child mg : rOK mg -> rOK (mg+1) -> exists gr,gr<=4*P+13 /\ slot0 gr (4*P+13) P mg (bandFront P y x) (bandSlot f d r x).
Proof. intros R0 R1. exact (reads_zero _ _ _ (band_reads 0 mg ltac:(lia) R0 R1)). Qed.
Theorem band_fee : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g.
Proof. destruct slot_fee as (j & g & b & A & B & _). exists j,g,b. exact (conj A B). Qed.
Theorem band_turn : lin3xw4_visit.deepWalk d r x (bandBack f).
Proof.
 pose proof H as (RA & Pl & _ & _ & X12 & _ & _ & _ & (_ & H2 & Hf & W & _) & _). destruct (ready (S x) ltac:(lia)) as (V & L & Rp & Du & Li & Mk). pose proof (proj1 (proj1 RA)) as Big. destruct half_f as (F2 & F1).
 intros g R Fee. unfold bandBack. destruct (lowSide P (lin3e573_order.valueAt d r x (x/2))) eqn:Sd;pose proof Sd as Sd';unfold lowSide in Sd'.
 - apply Z.leb_le in Sd'. destruct (strip_at Sd') as (Nf & On).
   exact (lin3xw4_visit.strip_walk d r x V Rp Du Li Mk old_intact ltac:(lia) ltac:(lia) land H2 (pick P y (P-f-1)) ltac:(lia) W On g R Fee).
 - apply Z.leb_gt in Sd'. pose proof (fall_nums Sd') as Nm.
   refine (lin3xw4_visit.train_walk d r x V Rp Du Li Mk old_intact ltac:(lia) ltac:(lia) land H2 (P-f-1) ltac:(lia) W Sd' _ g R Fee).
   change (lin3e573_order.valueAt d r x (x/2)) with y. destruct (lin3xu2_core.cascadeH P (P-f-1) y) as [ws [[[q n] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
Qed.
Theorem band_visit A m R z c : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) m A -> x<m -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3e766_roll.afterPasses d r (S x) (x/2) m (bandSlot f d r x R)) m [] dst.
Proof.
 intros Fl Wk Lt St Rt. pose proof H as (RA & _ & _ & _ & X12 & Lo & _ & _ & (Ev & H2 & Hf & W & _) & _). destruct half_f as (F2 & F1). destruct band_fee as (j & g & b & F & Fee).
 exact (lin3xw4_visit.deep_visit (bandBack f) A d r i x m R z c Fl Wk Lt (ready m) Lo ltac:(lia) land Ev ltac:(lia) band_turn ltac:(rewrite F;exact Fee) St Rt).
Qed.
Section Last.
Variable m : nat.
Hypothesis Jm : S x<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Lemma layer : lin3xz0_layer.layerDate d r x m i.
Proof. pose proof H as (A1 & A2 & A3 & _ & A6 & A7 & A8 & A9 & _). pose proof forms as (Fa & _ & S0). unfold lin3xz0_layer.layerDate. cbv zeta. do 3 (split;[assumption|]). split;[exact (ready m)|]. do 3 (split;[assumption|]). split;[lia|]. split;[lia|exact Last]. Qed.
Theorem band_layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof. exact (lin3xz0_layer.layers d r x m i layer). Qed.
Theorem band_walk mg fr lo hi : lin3f56_lean.clearOK d r (S x) -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (bandFront P y x,3) lo hi (rowGrow d r x m) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) m (bandSlot f d r x T)).
Proof.
 intros Cl R0 R1 Lo Hi. pose proof H as (RA & Pl & _ & _ & X12 & _). destruct (ready (S x) ltac:(lia)) as (_ & _ & Rp & _ & Li & _). pose proof (proj1 (proj1 RA)) as Big.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 exact (lin3xy4_walk.saved_gen d r x m Big Pl Ok Jm Last band_layers _ _ mg fr lo hi (band_slot mg R0 R1) R0 R1 Lo Hi).
Qed.
End Last.
End Band.
End lin3xz3_band.

Module lin3xz1_band.
(* The even band AP .. 8.67 X, the row one short of its deadline: lin3xz3_band.bandRow, any row, any floor f.
   deep_read_slot1 : a strip past AP from the front F1, either register x0 (lin3xz1_drops.at0; two trains: lin3xz1_read1.two_trains1); band_one :
   bandSlot from F1 has the exit front of lin3xz3_band.band_slot; band_read1 : x0 = 1. *)
Module Strip.
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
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
Local Notation grow1 b := (match b with None => 2*P+6 | Some _ => 4*P+12+(1-x0) end).
Theorem deep_read1 mg g r y s : r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xw4_num.roomFor P i x g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3e714_reserve.margin mg (p4 P) lin3e93_sweep.K1 (1-x0) y 3 s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6) r e /\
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
Theorem deep_read_slot1 mg g b y s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xw4_read.deepRead P i x g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3e714_reserve.margin mg (p4 P) lin3e93_sweep.K1 (1-x0) y 3 s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3xz1_drops.at0 x0 (mg+1) (Pnx P) (lin3xw4_read.frontD b) (y+grow1 b) e /\
  forall R,den (highBack P i x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Gu & Rd) Y Lim Fr. pose proof (proj1 Rg) as Big. destruct b as [gf|].
 - destruct Rd as (Rm & Pb & Rb).
   destruct (deep_read1 mg g 1 y s ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;(clear - Big;lia))) as Lm.
   assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R1;lia).
   destruct (lin3xu3_core.lone_word (mg+1) P (1-x0) (y+2*P+6) e1 gf (Nat.le_sub_l 1 x0) R ltac:(lia) M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans x0 _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x0 _ _ _ It))|]. split.
   + unfold lin3xw4_read.frontD. replace (y+(4*P+12+(1-x0))) with (y+2*P+6+(1-x0)+(2*P+3)+3) by lia. destruct x0;exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct (deep_read1 mg g 3 y s ltac:(lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. unfold lin3xw4_read.frontD. replace (y+(2*P+6)) with (y+2*P+6) by lia. destruct x0;exact M1.
Qed.
End Deep.
End Strip.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation scale := lin3e774_residue.scale.
Local Notation fitF := lin3xx3_fit.fitF.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Section Band.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : lin3xz3_band.bandRow d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slotB back := (lin3xw4_visit.deepSlot back d y (lin3e729_caller.returnFields d r x)).
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation f1Read := lin3xz1_drops.f1Read.
Lemma strip_one x0 n mg : S n+f<=P -> lin3xu2_core.onStrip P (S n) y -> rOK mg -> rOK (mg+1) -> f1Read x0 P mg (lin3xw4_link.deepFront x) (slotB (fun P=>lin3xu2_row.highBack P n)).
Proof.
 intros Nf On R0 R1. destruct (lin3xz3_band.slot_fee d r x i f H) as (js & g & b & F & _ & (Gu & Fe) & Em). pose proof (lin3xz3_band.high_slot d r x i f H) as Hs. pose proof (lin3xz3_band.row_mod d r x i f H) as X3.
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _). pose proof RA as (Rg & Ch & _). pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 (lin3xz3_band.adic d r x i f H)) as Fo. pose proof (proj1 Rg) as Big. destruct (lin3xz3_band.half_f d r x i f H) as (F2 & F1).
 assert (J:dh d+S n<P) by lia.
 assert (Dr:lin3xw4_read.deepRead P n y g b).
 { split;[exact Gu|]. destruct b as [gf|].
   - destruct Fe as ((b0 & c0 & Eg & Eb & Ec) & _ & _ & Pb & Rb). split;[rewrite Eg;exact (lin3xz3_deep.room_zero P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On b0 c0 RA Eb Ec)|exact (conj Pb Rb)].
   - destruct Fe as (Fl & Fr3). exact (lin3xz3_deep.room_two P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On g Fl Gu Fr3). }
 assert (Ff:lin3xw4_read.frontD b=lin3xw4_link.deepFront x) by (unfold lin3xw4_link.deepFront;rewrite <-Em;destruct b;reflexivity).
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff. intros q s Q1 Q2 Fr.
 destruct (Strip.deep_read_slot1 x0 P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
 exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. assert (Gr:1<=match b with None => 2*P+6 | Some _ => 4*P+12+(1-x0) end<=4*P+13) by (destruct b;lia). split;[lia|]. split;[lia|exact E].
Qed.
Lemma train_one x0 mg : x0<=1 -> (512*scale P<15*chargeAt P y)%Z -> rOK mg -> rOK (mg+1) -> f1Read x0 P mg (lin3xw4b_link.trainFront x) (slotB (fun P0=>lin3xu2_row.leanBack P0 (P0-f-1))).
Proof.
 intros X01 Hi R0 R1. destruct (lin3xz3_band.slot_fee d r x i f H) as (js & g & b & F & _ & (Gu & Fe) & Em). pose proof (lin3xz3_band.fall_nums d r x i f H Hi) as Nm.
 pose proof H as (RA & Pl & _). pose proof RA as (Rg & Ch & _). pose proof (proj1 (lin3xz3_band.adic d r x i f H)) as Fo. pose proof (proj1 Rg) as Big. destruct (lin3xz3_band.half_f d r x i f H) as (F2 & F1). pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 destruct (lin3xu2_core.cascadeH P (P-f-1) y) as [ws [[[q0 n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (lin3e774_residue.scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 pose proof (lin3xu9_mark.scale_mono f P ltac:(lia)) as Hh. pose proof (lin3e774_residue.scale_pos f) as H1.
 assert (Hs:p4 f=scale f) by apply lin3xv7_root.p4_scale.
 assert (Sx:Z.to_N (Z.of_nat (6*lin3k_phi.Lp q0+2)-2)=lin3e525_tick.sixGap q0) by (rewrite <-lin3xe3_bottom.six_as;lia).
 assert (Fit:Forall (fitF P f) (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))).
 { unfold lin3xu2_row.dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xx3_fit.fitF,lin3xu2_core.sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite lin3e774_residue.scaleS in LP. lia.
     + eapply Forall_impl;[|exact All]. intros z Hz. cbv beta in Hz. unfold lin3xx3_fit.fitF. lia.
   - constructor;[|constructor]. rewrite Sx. exact (lin3xx3_read.six_fit P f q0 Fo ltac:(lia) ltac:(lia)). }
 assert (Le:forall b0,lin3exi_bottom.endRes b0 (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))=2).
 { intro b0. unfold lin3xu2_row.dropped. rewrite lin3exi_bottom.endRes_snoc,Sx. exact (lin3e111_int.six_res q0). }
 assert (Ln:length (lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2)))=P-f+2) by (unfold lin3xu2_row.dropped;rewrite length_app,length_map,length_app;cbn [length] in *;lia).
 set (ds:=lin3xu2_row.dropped ((lin3xu2_core.sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q0+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (lin3b1_jump.LpN q0)-6)).
 assert (Rf:fitF P f r0) by (unfold lin3xx3_fit.fitF,r0;rewrite Hs,Pn;clear - Rb Sq H1 X1;lia).
 assert (Rz:(0<= -T-8*Z.of_N (lin3b1_jump.LpN q0)-6)%Z) by (clear - Rb H1;lia).
 assert (Fg:fitF P f g).
 { unfold lin3xx3_fit.fitF. split;[|exact Gu]. rewrite Hs. destruct b as [gf|];[destruct Fe as (_ & _ & A & _)|destruct Fe as (A & _)];clear - A Hh Sq X1;lia. }
 assert (Sh:forall Y,lin3xu2_row.leanBack P (P-f-1) y g Y=trailRuns (g0::gs) (runsA q0 (Some r0) (runsA n (Some g) Y))) by (intro Y;unfold lin3xu2_row.leanBack;rewrite Ec;fold ds;rewrite Ed;reflexivity).
 pose proof (fun q s=>lin3xz1_read1.two_trains1 x0 P f X01 Fo q0 n g0 gs r0 g mg q s Fit Le ltac:(lia) ltac:(lia) ltac:(lia) Rf (lin3xv9_fall.mod4_two _ Rz Rm) Fg R0 R1) as Rd.
 unfold lin3xw4b_link.trainFront. intros q s Q1 Q2 Fr. destruct (Rd q s Q1 ltac:(lia) Fr) as (o & l & e & Run & Mg & D). destruct b as [gf|];rewrite <-Em.
 - destruct Fe as (_ & Rm1 & _ & Pb & Rb3). rewrite Rm1 in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   destruct (lin3ya4_miss1.older_word x0 P X01 ltac:(lia) gf (mg+1) (q+2*P+8-x0) e Ch Pb Rb3 R1 ltac:(unfold Pnx in Q1;lia) ltac:(unfold lin3e723_train.wideEnough;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2,(q+2*P+8-x0+(2*P+3+x0)). split;[exact (lin3xu3_core.StepX_trans x0 _ _ _ _ _ _ _ Run Run2)|]. split;[clear -M2;destruct x0;exact M2|]. split;[lia|]. split;[lia|]. intro Y. rewrite Sh,D,D2. reflexivity.
 - destruct Fe as (_ & Rs). rewrite Rs in Mg. exists o,l,e,(q+2*P+8-x0). split;[exact Run|]. split;[clear -Mg X01;destruct x0 as [|[|x1]];[exact Mg|exact Mg|exfalso;lia]|]. split;[lia|]. split;[lia|]. intro Y;rewrite Sh;exact (D Y).
Qed.
(* The slot from F1: the exit front of lin3xz3_band.band_slot *)
Theorem band_one x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> f1Read x0 P mg (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x).
Proof.
 intros X01 R0 R1. unfold lin3xz3_band.bandFront. destruct (lin3xz3_band.lowSide P y) eqn:Sd;pose proof Sd as Sd';unfold lin3xz3_band.lowSide in Sd'.
 - apply Z.leb_le in Sd'. destruct (lin3xz3_band.strip_at d r x i f H Sd') as (Nf & On). intros q s Q1 Q2 Fr. destruct (strip_one x0 _ mg Nf On R0 R1 q s Q1 Q2 Fr) as (o & l & e & q1 & B1 & B2 & B3 & B4 & B5).
   exists o,l,e,q1. split;[exact B1|]. split;[exact B2|]. split;[exact B3|]. split;[exact B4|]. intro R. rewrite <-B5. unfold lin3xz3_band.bandSlot,lin3xw4_visit.deepSlot,lin3xz3_band.bandBack. cbv zeta. rewrite Sd. reflexivity.
 - apply Z.leb_gt in Sd'. intros q s Q1 Q2 Fr. destruct (train_one x0 mg X01 Sd' R0 R1 q s Q1 Q2 Fr) as (o & l & e & q1 & B1 & B2 & B3 & B4 & B5).
   exists o,l,e,q1. split;[exact B1|]. split;[exact B2|]. split;[exact B3|]. split;[exact B4|]. intro R. rewrite <-B5. unfold lin3xz3_band.bandSlot,lin3xw4_visit.deepSlot,lin3xz3_band.bandBack. cbv zeta. rewrite Sd. reflexivity.
Qed.
Theorem band_read1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x).
Proof. intros R0 R1. exact (lin3xz1_walk.slotF1_of _ _ _ _ (band_one 1 mg (le_n _) R0 R1)). Qed.
Lemma band_tags : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) (lin3xz3_band.half_le x) (lin3xz3_band.marks d r x i f H)). Qed.

End Band.
End lin3xz1_band.
