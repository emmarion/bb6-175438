(* lin3xz1_strip (stage lin3xz1; written by work/lin3xz1/gen7.py, the facts from lin3xx7_link's Section Low): AN UNPAID ROW AT AN EVEN DATE ON A STRIP, PRICE AT MOST AP, THE DATE ONE BEFORE THE LAST DATE.  Row (d,r), date x, index i, strip n are arguments.
   lowEdge : lin3xx7_link.lowDate at the last date S x, without S x < m and without marker 0 before the last date.   Prices past AP: lin3xz1_band.
   low_read (from FE / KV and from F1: the SAME exit front deepFront x), low_visit, low_walk (no layer), low_raised (last date S (S x), marker 0 of S x gone).  No level cap, no width, no test. *)
From L3 Require lin3xz1_drops lin3xz1_walk.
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
From L3 Require lin3xx7_strip lin3xx7_read lin3xd0_row lin3xt9_core lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_link lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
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
Local Notation deepFront := lin3xw4_link.deepFront.
Definition lowEdge d r (x i n:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ x<S x /\ 12<=x /\
 (dM d<y)%Z /\ (0<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P n y /\ (x mod 4=2 \/ (150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P n y)<=3999*4^Z.of_nat P)%Z)) /\ 2<=dh d /\ dh d+n<P /\ n<=P/2 /\ lin3xu2_seed.windowed P (dh d) y) /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Section Low.
Variables (d:ldat) (r:Z) (x i n:nat).
Hypothesis H : lowEdge d r x i n.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n) d y (lin3e729_caller.returnFields d r x)).
Lemma l_half_le : x/2<=x. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma l_forms : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof.
 pose proof (proj1 (proj1 H)) as R.
 split;[exact (lin3h78_wide.ap_form _ R)|]. split;[exact (lin3h78_wide.toll_form _ R)|exact (lin3w11_rows.size_pow _ (proj1 R))].
Qed.
Lemma l_band : (0<y<tollL P)%Z.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & B & _). destruct l_forms as (_ & T & S0). lia. Qed.
Lemma l_pos_price : (0<=y)%Z.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _). lia. Qed.
Lemma l_marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof.
 intro Hj. destruct H as (_ & Pl & Kp & Rd & Jm & X12 & _ & A & B & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _). destruct l_forms as (Fa & _ & S0).
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia). pose proof l_half_le as Hx.
 assert (X0:(0<4^Z.of_nat P)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (T:(3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|exact Kp|rewrite L;pose proof (lin3e766_growth.fifty i) as F;lia|lia|].
   replace (S (x/2-1)) with (x/2) by lia. change (0<=y)%Z. lia. }
 replace (S (x/2-1)) with (x/2) in T by lia. change (valueAt d r x (x/2)) with y in T.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.
Lemma l_phase : exists j s,s<=3 /\ x=lin3e565_seed.thirdDate j+s /\ x mod 4=(1+s) mod 4.
Proof.
 destruct H as (_ & _ & _ & _ & _ & X12 & _). exists (lin3e565_tail.thirdLength x),(x-lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
 destruct (lin3e565_tail.third_tail x ltac:(lia)) as (T1 & T2). split;[lia|]. split;[lia|].
 set (j:=lin3e565_tail.thirdLength x) in *. unfold lin3e565_seed.thirdDate in *. set (s:=x-(9+4*j)) in *.
 replace x with (1+s+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Lemma l_old_intact : lin3e664_solid.intact d r x (x/2).
Proof.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _). destruct (Rd ltac:(lia)) as (V & L & _). pose proof V as (D & Rg & Cap & _). pose proof l_half_le as Hx.
 unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall. intros j I. apply in_seq in I.
 pose proof (l_marks j ltac:(lia)) as A. pose proof (lin3e573_order.mark_order d r (x-1) j x j D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) as B.
 change (lin3e530_ledger.passAt (dlam d) (dkap d) r (x-1) j) with (valueAt d r (x-1) j).
 pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. pose proof (lin3e38_sz.n_A P Rg) as N1. lia.
Qed.
Lemma l_low_slot : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof.
 pose proof l_old_intact as Old.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _ & _ & _ & (Ev & Ld & _ & H2 & J & _) & _). destruct (Rd ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct (lin3xx7_strip.row_scan d r x V Rp Du Old ltac:(lia) ltac:(lia) Ld) as (Sc & LP & _).
 pose proof (lin3e669_align.floor_value d r x 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r x (proj1 V)) in A0. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3xd0_row.cross_short d (lin3e570_row.rowIn d r x) (lin3e594_prefix.saved d r x (x/2)) 0%N 0%N (Z.to_N (lin3e570_row.rowIn d r x+Z.of_N (lin3e9_unit.bOf (S P) 0))) Sc (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & a & b & _ & E0 & CD & _).
 rewrite LP in CD. exists (lin3e15_ucls.ue (dcl d)),a,b. exact (conj E0 CD).
Qed.
Lemma l_row_mod : (y mod 4=3)%Z.
Proof. destruct H as (_ & Pl & _ & _ & _ & X12 & _). pose proof (Nat.div_lt x 2 ltac:(lia) ltac:(lia)). exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(lia)). Qed.
Lemma l_token_big G : lin3e38_sz.RegSz P -> lin3h101_row.tokenGap P G -> lin3e288_reserve.rich P G.
Proof.
 intros Rg (z & ((Lo & _) & _) & ->). pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 Rg);lia)) as Sp. pose proof (p4_nonneg (Pnx P)) as N0.
 unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia.
Qed.
(* THE SLOT: its fee pays the visit, holds the short word on every strip, and has the older word behind it at x = 0 mod 4 *)
Theorem l_slot_deep : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xx7_read.lowRead P n y g b /\ lin3xw4_read.frontD b=deepFront x.
Proof.
 pose proof l_low_slot as Sl. pose proof l_row_mod as X3. pose proof l_pos_price as Yp.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _ & _ & _ & (Ev & Ld & (On & Rz) & H2 & J & J2 & W) & Early & _). destruct (Rd ltac:(lia)) as (V & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof RA as (Rg & Ch & _).
 destruct l_phase as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x RA D4 L2 S3 Es Early) as (Bg & Fb).
 assert (Sq:(exists A,A=lin3e774_residue.scale P /\ 1000000<=A)%Z) by (eexists;split;[reflexivity|exact (lin3e38_sz.A_big P Rg)]). destruct Sq as (A & EA & A6).
 assert (Pn:(p4 (Pnx P)=65536*((A*A)*(A*A)))%Z) by (rewrite EA;apply lin3xu3_num.pnx_big).
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - assert (E1:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 1) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   assert (Ej:lin3e565_tail.thirdLength x=j) by (apply (lin3w01_ties.len_of x j 1);[lia|unfold lin3e565_seed.thirdDate in Es;lia]).
   rewrite (lin3e767_fund.phase_one d r x E1) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A3). injection Fb as Rn.
   assert (Rc:lin3e288_reserve.rich P (lin3e566_stream.rowGap d r j)).
   { apply (l_token_big _ Rg). apply (lin3i49_form.token_row d r j RA D4 L2). intros a Ha. apply Early. lia. }
   destruct (Early (lin3e565_seed.thirdDate j) ltac:(unfold lin3e565_seed.thirdDate in *;lia)) as (Q0 & _).
   do 3 eexists. split;[reflexivity|]. unfold lin3e767_fund.slotFee in *. rewrite Ej in *. cbv zeta in *.
   split;[exact (lin3exk_root.hold_enough P _ _ Rg Rc Q0)|]. split;[|unfold deepFront;rewrite Em;reflexivity].
   split;[exact (proj2 A3)|]. apply (lin3xx7_read.room_two P (dh d) n y Rg Ch D4 X3 H2 J J2 W Yp Ld Sl On);[|exact (proj2 A3)|exact Rn].
   pose proof (lin3xu3_num.hold_big P _ _ Rg Rc Q0) as Hb. rewrite <-EA in *. nia.
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   assert (Ej:lin3e565_tail.thirdLength x=j) by (apply (lin3w01_ties.len_of x j 3);[lia|unfold lin3e565_seed.thirdDate in Es;lia]).
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6' & A7)).
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   assert (Ec:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (S (lin3e565_seed.thirdDate j))))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   do 3 eexists. split;[reflexivity|]. rewrite Ej in *. pose proof (p4_nonneg (Pnx P)) as N0.
   split;[exact (lin3e776_enough.fee_enough P _ _ Rg (proj1 Eb) (proj1 Ec))|]. split;[|unfold deepFront;rewrite Em;reflexivity].
   split;[lia|]. split;[exact (lin3xx7_read.room_zero P (dh d) n y Rg Ch D4 X3 H2 J J2 W Yp Ld Sl On _ _ RA Eb Ec ltac:(destruct Rz as [Rz|Rz];[exfalso;clear -Rz Em;change ((1+3) mod 4) with 0 in Em;lia|exact Rz]))|exact (conj A5 A7)].
Qed.
Theorem low_read mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg (deepFront x) slot /\ lin3xz1_walk.slotF1 P mg (deepFront x) slot.
Proof.
 intros R0 R1. pose proof l_low_slot as Hs. pose proof l_row_mod as X3. destruct l_slot_deep as (js & g & b & F & _ & Dr & Ff).
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & Y1 & _ & (_ & Ld & On & H2 & J & J2 & W) & _). pose proof (proj1 (proj1 RA)) as Big.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff. split;intros q s Q1 Q2 Fr.
 - destruct (lin3xx7_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 J J2 W (Z.lt_le_incl _ _ Y1) Ld Hs (proj1 On) mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
   exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. assert (Gr:1<=lin3xw4_read.growD P b<=4*P+13) by (unfold lin3xw4_read.growD;destruct b;lia). split;[lia|]. split;[lia|exact E].
 - destruct (lin3xz1_drops.low_read_slot1 P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 J J2 W (Z.lt_le_incl _ _ Y1) Ld Hs (proj1 On) mg g b q s R0 R1 Dr Q1 Q2 Fr) as (o & l & e & A & C & E).
   exists o,l,e. eexists. split;[exact A|]. split;[exact C|]. assert (Gr:1<=match b with None => 2*P+6 | Some _ => 4*P+12 end<=4*P+13) by (destruct b;lia). split;[lia|]. split;[lia|exact E].
Qed.
Lemma low_tags : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) l_half_le l_marks). Qed.
Theorem low_visit A R z c : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.cascadeBack P n) d r x (S x) R) (S x) [] dst.
Proof.
 intros Fl Wk St Rt. pose proof l_old_intact as Old. destruct l_slot_deep as (js & g & b & F & Fee & _).
 pose proof H as (RA & _ & _ & Rdy & Jm & X12 & Q & _ & _ & (Ev & Ld & On & H2 & N1 & _ & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 apply (lin3xx7_strip.deep_visit (fun P=>lin3xu2_row.cascadeBack P n) A d r i x (S x) R z c Fl Wk ltac:(lia) Rdy Q ltac:(lia) Ld Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
 exact (lin3xx7_strip.low_walk d r x V Rp Du Old ltac:(lia) ltac:(lia) Ld H2 n N1 W (proj1 On)).
Qed.
Theorem low_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S x)+4<=limit P ->
 walkB mg P (fr,3) (deepFront x,3) lo hi (rowGrow d r x (S x)) 1 (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.cascadeBack P n) d r x (S x)).
Proof.
 intros R0 R1 Lo Hi. pose proof H as (((Big & _) & _) & _ & _ & _ & _ & X12 & _). destruct (low_read mg R0 R1) as (A & B).
 pose proof (lin3xz1_walk.zero_walk d r x Big ltac:(lia) low_tags slot _ _ mg fr lo hi A B R0 Lo Hi) as G. destruct fr;exact G.
Qed.
Theorem low_raised mg fr lo hi : lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>lin3f27_link.FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S (S x))+4<=limit P ->
 walkB mg P (fr,3) (deepFront x,3) lo hi (rowGrow d r x (S (S x))) 1 (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.cascadeBack P n) d r x (S (S x))).
Proof.
 intros Sp Dg Nf R0 R1 Lo Hi. pose proof H as (((Big & _) & _) & Pl & _ & Rd & _ & X12 & _ & _ & _ & _ & _ & Cl). destruct (Rd ltac:(lia)) as (_ & _ & Rp & _ & Li & _). destruct (low_read mg R0 R1) as (A & _).
 exact (lin3xz1_walk.raised_walk d r x Big ltac:(lia) low_tags Pl Rp Li Cl Dg slot _ mg fr lo hi A Sp Nf R0 Lo Hi).
Qed.
End Low.
