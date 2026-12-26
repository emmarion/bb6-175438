(* lin3xz3_band (stage lin3xz3; work/lin3xz3/gen_band.py joins the hand-written parts with high_slot, phase and slot_fee, which follow lin3xw4b_link):
   THE EVEN BAND AP .. 8.67 X OF ANY ROW, ONE LAW WITHOUT AN EXCEPTION.  The row is an argument (d, r), its date x, a last date m; no route, no level.
   bandRow    : the premises: the row and its date, no last date, no marker before one.  Beyond lin3xw4_link.deepDate it asks lin3xz3_num.adicAt on the price; it does NOT ask a strip, a landing or a depth.
   bandSlot, bandFront : the tape left in the slot and the exit front, by name (bandBack f, f = the polynomial floor).
   band_slot  : slotRead at every margin (pinch, fold, line);   band_child : slot0 at every margin (child);   band_turn, band_visit : the visit, x < m;   band_layers, band_walk : S x < m and the marker before m.
   strip_at, lin3xz3_deep.deep_facts (15 A <= 512 X: a strip S n with S n + f <= P) and fall_nums (above: a whole train after P - f drops): the cascade numbers by themselves.   lin3xw4 / lin3xw4b are the case f = P/2. *)
From L3 Require lin3xz3_num lin3xz3_deep lin3xz3_train lin3xx3_fit lin3xx3_deep lin3xx3_read lin3xz0_layer lin3xy6_law lin3xx7_law lin3xw4_row lin3ya4_miss1 lin3xu3_core lin3f79_base lin3xv9_fall lin3xu9_cast lin3xs6_z_e714_reserve lin3xw4_link lin3xe3_bottom lin3xv9_read lin3f23_bottom lin3xy4_walk lin3h97_row lin3v13_scan lin3e666_tail lin3e674_clock lin3e775_seed lin3e774_land lin3x11_guard.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xw4b_read lin3xv9_deep lin3xv7_read lin3xv7_root lin3xu9_mark lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
From L3 Require Import lin3ya8_z_xv4_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation scale := lin3e774_residue.scale.
Local Notation rN := lin3e105_skel.rN.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation slotRead := lin3xx7_law.slotRead.
Local Notation slot0 := lin3xy6_law.slot0.
(* the strip of a price on S 1 .. S N, by search *)
Fixpoint pick P (y:Z) (N:nat) : nat := match N with 0 => 0 | S M => if Z.leb (8*scale P) (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S M)))) then pick P y M else S M end.
Lemma pick_on P y N : (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P 1)<8*scale P)%Z -> (8*scale P<=15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S N))))%Z -> pick P y N<=N /\ lin3xu2_core.onStrip P (S (pick P y N)) y.
Proof.
 intro Lo. induction N as [|N IH];intro Hi.
 - split;[apply le_n|exact (conj Lo Hi)].
 - cbn [pick]. destruct (Z.leb_spec (8*scale P) (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S N))))) as [A|A].
   + destruct (IH A) as (L & O). split;[lia|exact O].
   + split;[lia|exact (conj A Hi)].
Qed.
(* THE NAMED TAPE AND FRONT.  low side: 15 A <= 512 X *)
Definition lowSide P (y:Z) : bool := Z.leb (15*lin3e772_index.chargeAt P y) (512*scale P).
Definition bandBack (f P:nat) (y:Z) (g:N) (R:list run) : list run := if lowSide P y then lin3xu2_row.highBack P (pick P y (P-f-1)) y g R else lin3xu2_row.leanBack P (P-f-1) y g R.
Definition bandFront P (y:Z) (x:nat) : lin3f27_link.front := if lowSide P y then lin3xw4_link.deepFront x else lin3xw4b_link.trainFront x.
Definition bandSlot (f:nat) d r (x:nat) : list run->list run := lin3xw4_visit.deepSlot (bandBack f) d (lin3e570_row.rowPrice d r x) (lin3e729_caller.returnFields d r x).
(* THE PREMISES: no last date *)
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
Lemma half_le : x/2<=x. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma forms : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof.
 pose proof (proj1 (proj1 H)) as R.
 split;[exact (lin3h78_wide.ap_form _ R)|]. split;[exact (lin3h78_wide.toll_form _ R)|exact (lin3w11_rows.size_pow _ (proj1 R))].
Qed.
Lemma marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof.
 intro Hj. destruct H as (_ & Pl & Kp & _ & X12 & _ & A & B & _). destruct (ready (S x) ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _). destruct forms as (Fa & _ & S0).
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia). pose proof half_le as Hx.
 assert (X0:(0<4^Z.of_nat P)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (T:(3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|exact Kp|rewrite L;pose proof (lin3e766_growth.fifty i) as F;lia|lia|].
   replace (S (x/2-1)) with (x/2) by lia. change (0<=y)%Z. lia. }
 replace (S (x/2-1)) with (x/2) in T by lia. change (valueAt d r x (x/2)) with y in T.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.

Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof.
 pose proof H as (RA & Pl & _ & _ & X12 & _). destruct (ready (S x) ltac:(lia)) as (V & L & _). pose proof V as (D & Rg & Cap & _). pose proof half_le as Hx.
 unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall. intros j I. apply in_seq in I.
 pose proof (marks j ltac:(lia)) as A. pose proof (lin3e573_order.mark_order d r (x-1) j x j D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) as B.
 change (lin3e530_ledger.passAt (dlam d) (dkap d) r (x-1) j) with (valueAt d r (x-1) j).
 pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. pose proof (lin3e38_sz.n_A P Rg) as N1. lia.
Qed.

Lemma adic : lin3xz3_num.adicAt P f y. Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Ad) & _). exact Ad. Qed.
(* the sliver above AP is empty *)
Lemma over : (8*4^Z.of_nat P+11*Z.of_nat P+95<=y)%Z.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & A & _). pose proof forms as (Fa & _). pose proof (lin3xz3_num.sliver_empty P f y adic) as N. lia. Qed.
Lemma land : lin3xw4_visit.landing P y.
Proof. pose proof H as (RA & _ & _ & _ & _ & _ & _ & A & _). pose proof forms as (_ & _ & S0). exact (lin3xw4_row.landing_of P y (proj1 RA) over ltac:(lia)). Qed.
Lemma half_f : 2*f<=P /\ 128<=f.
Proof. destruct (proj1 adic) as (_ & Fl1 & Fl2 & _). pose proof (Nat.div_mod_eq P 2). lia. Qed.
Lemma high_slot : exists a b G,lin3xu2_core.highSlot P y a b G.
Proof.
 pose proof old_intact as Old.
 pose proof H as (RA & Pl & _ & _ & X12 & _ & _ & _ & (Ev & H2 & Hf & W & Ad) & _). pose proof land as Ld. pose proof half_f as (Fl3 & Fl1). destruct (ready (S x) ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct (lin3xw4_visit.row_scan d r x V Rp Du Li Mk Old ltac:(lia) ltac:(lia) Ld) as (Sc & LP & _).
 pose proof (lin3e669_align.floor_value d r x 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r x (proj1 V)) in A0. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3xu2_row.enter_row d (lin3e570_row.rowIn d r x) (lin3e594_prefix.saved d r x (x/2)) 0%N 0%N (Z.to_N (lin3e570_row.rowIn d r x+Z.of_N (lin3e9_unit.bOf (S P) 0))) Sc (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & a & b & G & _ & _ & Sl & _).
 rewrite LP in Sl. exists a,b,G. exact Sl.
Qed.
Lemma phase : exists j s,s<=3 /\ x=lin3e565_seed.thirdDate j+s /\ x mod 4=(1+s) mod 4.
Proof.
 destruct H as (_ & _ & _ & _ & X12 & _). exists (lin3e565_tail.thirdLength x),(x-lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
 destruct (lin3e565_tail.third_tail x ltac:(lia)) as (T1 & T2). split;[lia|]. split;[lia|].
 set (j:=lin3e565_tail.thirdLength x) in *. unfold lin3e565_seed.thirdDate in *. set (s:=x-(9+4*j)) in *.
 replace x with (1+s+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. destruct H as (_ & Pl & _ & _ & X12 & _). pose proof (Nat.div_lt x 2 ltac:(lia) ltac:(lia)). exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(lia)). Qed.
Lemma token_big G : lin3e38_sz.RegSz P -> lin3h101_row.tokenGap P G -> lin3e288_reserve.rich P G.
Proof.
 intros Rg (z & ((Lo & _) & _) & ->). pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 Rg);lia)) as Sp. pose proof (p4_nonneg (Pnx P)) as N0.
 unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia.
Qed.
Definition feeOK (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => (446*(scale P*scale P)<=Z.of_N g)%Z /\ rN g=3
 | Some gf => (exists b0 c0,g=lin3e271_full.train_cost P b0 c0 /\ lin3e722_price.earlyPrice P b0 /\ lin3e722_price.earlyPrice P c0) /\ rN g=1 /\ (scale P<=Z.of_N g)%Z /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Theorem slot_fee : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ feeOK g b /\ match b with None => 2 | Some _ => 0 end=x mod 4.
Proof.
 pose proof H as (RA & Pl & _ & _ & X12 & _ & _ & _ & (Ev & _) & Early). destruct (ready (S x) ltac:(lia)) as (V & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof RA as (Rg & Ch & _).
 destruct phase as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x RA D4 L2 S3 Es Early) as (Bg & Fb).
 assert (Sq:(exists A,A=lin3e774_residue.scale P /\ 1000000<=A)%Z) by (eexists;split;[reflexivity|exact (lin3e38_sz.A_big P Rg)]). destruct Sq as (A & EA & A6).
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P),<-EA in Hf. pose proof (proj1 Rg) as Big.
 assert (Pn:(p4 (Pnx P)=65536*((A*A)*(A*A)))%Z) by (rewrite EA;apply lin3xu3_num.pnx_big).
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - assert (E1:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 1) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   assert (Ej:lin3e565_tail.thirdLength x=j) by (apply (lin3w01_ties.len_of x j 1);[lia|unfold lin3e565_seed.thirdDate in Es;lia]).
   rewrite (lin3e767_fund.phase_one d r x E1) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A3). injection Fb as Rn.
   assert (Rc:lin3e288_reserve.rich P (lin3e566_stream.rowGap d r j)).
   { apply (token_big _ Rg). apply (lin3i49_form.token_row d r j RA D4 L2). intros a Ha. apply Early. lia. }
   destruct (Early (lin3e565_seed.thirdDate j) ltac:(unfold lin3e565_seed.thirdDate in *;lia)) as (Q0 & _).
   do 3 eexists. split;[reflexivity|]. unfold lin3e767_fund.slotFee in *. rewrite Ej in *. cbv zeta in *.
   split;[exact (lin3exk_root.hold_enough P _ _ Rg Rc Q0)|]. split;[|rewrite Em;reflexivity].
   split;[exact (proj2 A3)|]. split;[|exact Rn]. pose proof (lin3xu3_num.hold_big P _ _ Rg Rc Q0) as Hb. rewrite <-EA in Hb|-*. nia.
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   assert (Ej:lin3e565_tail.thirdLength x=j) by (apply (lin3w01_ties.len_of x j 3);[lia|unfold lin3e565_seed.thirdDate in Es;lia]).
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6' & A7)).
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   assert (Ec:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (S (lin3e565_seed.thirdDate j))))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   do 3 eexists. split;[reflexivity|]. rewrite Ej in *. pose proof (p4_nonneg (Pnx P)) as N0.
   split;[exact (lin3e776_enough.fee_enough P _ _ Rg (proj1 Eb) (proj1 Ec))|]. split;[|rewrite Em;reflexivity].
   split;[lia|]. split;[do 2 eexists;split;[reflexivity|exact (conj Eb Ec)]|]. split;[exact A4|]. split;[rewrite (lin3xv7_root.p4_scale P) in A3;lia|exact (conj A5 A7)].
Qed.
(* ONE FORM OF READING FOR BOTH REGISTERS: head digit x0 = 1 is StepM (slotRead), x0 = 0 is StepOKL (slot0) *)
Local Notation p4 := lin3e93_sweep.p4.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation chargeAt := lin3e772_index.chargeAt.
Definition endAt (x0:nat) mg (fr:lin3f27_link.front) q e : Prop := match fr with
 | lin3f27_link.F1 => margin (mg+1) (p4 (Pnx P)) K1 (1-x0) q 3 e | lin3f27_link.FV => margin (mg+1) (p4 (Pnx P)) KV x0 q 3 e | lin3f27_link.FE => False end.
Definition reads (x0:nat) mg fr (S0:list run->list run) : Prop := exists gr,gr<=4*P+13 /\ 1<=gr /\ forall q s,Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+(4*P+13)<=limit P -> lin3ya8_z_xu3_core.frontX x0 mg P q s ->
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
   destruct (lin3xz3_deep.deep_read P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On x0 mg g 1 q s X01 ltac:(lia) Gu Rm R0 R1 Q1 ltac:(lia) Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P (1-x0) (q+2*P+6+x0) e1 gf ltac:(lia) ltac:(unfold rOK in R1;lia) ltac:(lia) D4 Ch ltac:(unfold Pnx in Q1;lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x0 _ _ _ It))|]. split.
   + unfold endAt. replace (1-(1-x0)) with x0 in End by lia. replace (q+(4*P+13)) with (q+2*P+6+x0+(1-x0)+(2*P+3)+3) by lia. exact End.
   + intro R. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct Fe as (Fl & Fr3).
   assert (Rm:lin3xw4_num.roomFor P n y g 3) by exact (lin3xz3_deep.room_two P f (dh d) n y Rg Ch D4 X3 H2 J Nf Fo W Hs On g Fl Gu Fr3).
   exists (2*P+6+x0). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr.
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
 pose proof (fun q s=>lin3xz3_train.two_trains x0 P f X01 Fo q0 n g0 gs r0 g mg q s Fit Le ltac:(lia) ltac:(lia) ltac:(lia) Rf (lin3xv9_fall.mod4_two _ Rz Rm) Fg R0 R1) as Rd.
 unfold lin3xw4b_link.trainFront. destruct b as [gf|];rewrite <-Em.
 - destruct Fe as (_ & Rm1 & _ & Pb & Rb3). exists (4*P+10+x0). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr. destruct (Rd q s Q1 ltac:(lia) Fr) as (o & l & e & Run & Mg & D). rewrite Rm1 in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   destruct (lin3ya4_miss1.older_word x0 P X01 ltac:(lia) gf (mg+1) (q+2*P+7) e Ch Pb Rb3 R1 ltac:(unfold Pnx in Q1;lia) ltac:(unfold lin3e723_train.wideEnough;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ Run Run2)|]. split.
   + unfold endAt. replace (q+(4*P+10+x0)) with (q+2*P+7+(2*P+3+x0)) by lia. exact M2.
   + intro Y. rewrite Sh,D,D2. reflexivity.
 - destruct Fe as (_ & Rs). exists (2*P+7). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr. destruct (Rd q s Q1 ltac:(lia) Fr) as (o & l & e & Run & Mg & D). rewrite Rs in Mg.
   exists o,l,e. split;[exact Run|]. split;[unfold endAt;replace (q+(2*P+7)) with (q+2*P+7) by lia;exact Mg|intro Y;rewrite Sh;exact (D Y)].
Qed.
(* THE LAW OF THE BAND.  band_visit asks x < m only; band_layers and band_walk ask the marker before m and S x < m *)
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
