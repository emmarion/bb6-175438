(* lin3xw4b_link (stage lin3xw4b): THE REGISTER WALKS A ROW WHOSE DATE FELL AS A WHOLE TRAIN (15 A > 512 X, x <= 9 X, deepFall), any row (d,r), date x EVEN, last date m.  The frame is that of lin3xw4_link (a deep row); only the slot's reading differs.
   trainDate  : the numbers of the row
   trainFront : the exit front: FV at x = 2 mod 4, F1 at x = 0 mod 4, residue 3
   train_link : walkB with the same lo, hi, growth as a deep or a leaned row, so it stands in a list of rows by walk_app *)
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
Definition trainDate d r (x m i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x m /\ S x<m /\ 12<=x /\
 (dM d<y)%Z /\ (AP P<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ lin3xw4_visit.landing P y /\ (512*lin3e774_residue.scale P<15*lin3e772_index.chargeAt P y)%Z /\ 2<=dh d /\ dh d+P/2<P /\ (y<=9*X)%Z /\ lin3xv9_deep.deepFall P y /\ lin3xu2_seed.windowed P (dh d) y) /\
 0<wideMarker d r (m-1) /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition trainFront (x:nat) : lin3f27_link.front := match x mod 4 with 2 => lin3f27_link.FV | _ => lin3f27_link.F1 end.
Section Train.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis H : trainDate d r x m i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma half_le : x/2<=x. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma forms : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof.
 pose proof (proj1 (proj1 H)) as R.
 split;[exact (lin3h78_wide.ap_form _ R)|]. split;[exact (lin3h78_wide.toll_form _ R)|exact (lin3w11_rows.size_pow _ (proj1 R))].
Qed.
Lemma band : (AP P<y<tollL P)%Z.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & B & _). destruct forms as (_ & T & S0). lia. Qed.
Lemma marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof.
 intro Hj. destruct H as (_ & Pl & Kp & Rd & Jm & X12 & _ & A & B & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _). destruct forms as (Fa & _ & S0).
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia). pose proof half_le as Hx.
 assert (X0:(0<4^Z.of_nat P)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (T:(3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|exact Kp|rewrite L;pose proof (lin3e766_growth.fifty i) as F;lia|lia|].
   replace (S (x/2-1)) with (x/2) by lia. change (0<=y)%Z. lia. }
 replace (S (x/2-1)) with (x/2) in T by lia. change (valueAt d r x (x/2)) with y in T.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.
Lemma keep_x a : canKeep d r (S x+a) (savedCount d r (S x) (x/2) a).
Proof.
 destruct H as (_ & _ & _ & Rd & Jm & _ & Lo & _). destruct (Rd ltac:(lia)) as (V & L & Rp & Du & _ & Mk).
 exact (lin3e766_growth.restart_visits d r i x V L Rp Du Mk Lo a).
Qed.
Lemma pos_all a : a<m-S x -> 0<wideMarker d r (S x+a).
Proof.
 intro Le. destruct (keep_x a) as (_ & _ & Fo & _). destruct H as (_ & _ & _ & Rd & Jm & _ & _ & _ & _ & _ & Last & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _).
 pose proof (proj2 (lin3e663_drift.drift d r (S x+a) i (m-1-(S x+a)) D Cap L Fo)) as I0. replace (S x+a+(m-1-(S x+a))) with (m-1) in I0 by lia. lia.
Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof.
 pose proof H as (_ & Pl & _ & Rd & Jm & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _).
 intros a Ja. cbv zeta. split;[exact (pos_all a Ja)|]. split;[exact (keep_x a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r. exact (lin3e725_tag.tags_before d r x (x/2) Pl half_le marks).
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d r (S x+a) Pl).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (keep_x 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S x)) (x/2)) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (keep_x a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d r (S x+a) i D Cap L Fo)) as Dn.
     pose proof (lin3xe5_cut.retreat_two i) as R2. pose proof (pos_all (S a) Ja) as Z0.
     rewrite (Nat.add_succ_r (S x) a) in Z0 |- *. lia.
Qed.
Lemma phase : exists j s,s<=3 /\ x=lin3e565_seed.thirdDate j+s /\ x mod 4=(1+s) mod 4.
Proof.
 destruct H as (_ & _ & _ & _ & _ & X12 & _). exists (lin3e565_tail.thirdLength x),(x-lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
 destruct (lin3e565_tail.third_tail x ltac:(lia)) as (T1 & T2). split;[lia|]. split;[lia|].
 set (j:=lin3e565_tail.thirdLength x) in *. unfold lin3e565_seed.thirdDate in *. set (s:=x-(9+4*j)) in *.
 replace x with (1+s+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _). destruct (Rd ltac:(lia)) as (V & L & _). pose proof V as (D & Rg & Cap & _). pose proof half_le as Hx.
 unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall. intros j I. apply in_seq in I.
 pose proof (marks j ltac:(lia)) as A. pose proof (lin3e573_order.mark_order d r (x-1) j x j D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) as B.
 change (lin3e530_ledger.passAt (dlam d) (dkap d) r (x-1) j) with (valueAt d r (x-1) j).
 pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. pose proof (lin3e38_sz.n_A P Rg) as N1. lia.
Qed.
Lemma high_slot : exists a b G,lin3xu2_core.highSlot P y a b G.
Proof.
 pose proof old_intact as Old.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _ & _ & _ & (Ev & Ld & Hi5 & H2 & J & X9 & Dp & W) & _). destruct (Rd ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct (lin3xw4_visit.row_scan d r x V Rp Du Li Mk Old ltac:(lia) ltac:(lia) Ld) as (Sc & LP & _).
 pose proof (lin3e669_align.floor_value d r x 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r x (proj1 V)) in A0. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3xu2_row.enter_row d (lin3e570_row.rowIn d r x) (lin3e594_prefix.saved d r x (x/2)) 0%N 0%N (Z.to_N (lin3e570_row.rowIn d r x+Z.of_N (lin3e9_unit.bOf (S P) 0))) Sc (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & a & b & G & _ & _ & Sl & _).
 rewrite LP in Sl. exists a,b,G. exact Sl.
Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. destruct H as (_ & Pl & _ & _ & _ & X12 & _). pose proof (Nat.div_lt x 2 ltac:(lia) ltac:(lia)). exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(lia)). Qed.
Lemma token_big G : lin3e38_sz.RegSz P -> lin3h101_row.tokenGap P G -> lin3e288_reserve.rich P G.
Proof.
 intros Rg (z & ((Lo & _) & _) & ->). pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 Rg);lia)) as Sp. pose proof (p4_nonneg (Pnx P)) as N0.
 unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia.
Qed.
(* THE SLOT: its fee pays the visit and is read by the pass after the two trains; the older word stands behind it at x = 0 mod 4 *)
Theorem slot_train : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xw4b_read.trainRead P g b /\ lin3xw4b_read.frontT b=trainFront x.
Proof.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _ & _ & _ & (Ev & _) & _ & Early & _). destruct (Rd ltac:(lia)) as (V & L & _).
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
   split;[exact (lin3exk_root.hold_enough P _ _ Rg Rc Q0)|]. split;[|unfold trainFront;rewrite Em;reflexivity].
   split;[|exact Rn]. unfold lin3xv7_read.markFit. split;[|exact (proj2 A3)].
   pose proof (lin3xu3_num.hold_big P _ _ Rg Rc Q0) as Hb. rewrite <-EA in Hb. nia.
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   assert (Ej:lin3e565_tail.thirdLength x=j) by (apply (lin3w01_ties.len_of x j 3);[lia|unfold lin3e565_seed.thirdDate in Es;lia]).
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6' & A7)).
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   assert (Ec:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (S (lin3e565_seed.thirdDate j))))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   do 3 eexists. split;[reflexivity|]. rewrite Ej in *. pose proof (p4_nonneg (Pnx P)) as N0.
   split;[exact (lin3e776_enough.fee_enough P _ _ Rg (proj1 Eb) (proj1 Ec))|]. split;[|unfold trainFront;rewrite Em;reflexivity].
   split;[unfold lin3xv7_read.markFit;pose proof (lin3xv7_read.half_le P) as Hp;split;lia|]. split;[exact A4|exact (conj A5 A7)].
Qed.
Theorem train_link mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (trainFront x,3) lo hi (rowGrow d r x m) 1 (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.leanBack P (P/2-1)) d r x m).
Proof.
 intros R0 R1 Lo Hi q s Q St.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & _ & Hb & _ & Last & _ & Cl). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _).
 pose proof (proj1 (proj1 R)) as Big. pose proof half_le as Hx. destruct slot_train as (js & g & b & Fld & _ & Dr & Ff). pose proof high_slot as Hs. pose proof row_mod as X3. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))))) as (_ & _ & Hi5 & H2 & J & X9 & Dp & W).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 assert (Y0:(0<=y)%Z) by (pose proof band;destruct forms as (Fa & _ & S0);lia).
 pose proof layers as Gd. pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 unfold rowGrow in *. unfold lin3xw4_visit.deepRow,lin3e766_roll.afterPasses.
 assert (Et:exists a,m-S x=S a /\ m-x=S (S a)) by (exists (m-S x-1);lia). destruct Et as (a & Et & Et'). rewrite Et,Et' in *.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 assert (Sb:savedCount d r x (x/2) (S (S a))=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 rewrite Sa in Sv|-*. rewrite Sb in *. rewrite !Nat.mul_succ_l in Hi|-*.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. destruct Tg as [Len Tg].
 set (c:=wideMarker d r (m-1)) in *. clearbody c.
 assert (Q64:64<=q) by (unfold Pnx in Lo;lia).
 destruct (gaps_G mg P (fr,3) _ q s R0 ltac:(lia) Tg Q64 ltac:(rewrite Len;lia) ltac:(rewrite Len;destruct c;cbn;[exact I|destruct fr;cbn;auto]) St) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (trainM_ok _ _ _ E1) as Run1.
 assert (Fc:exists f2 a0,gapsG (fr,3) c=(f2,3) /\ f2<>lin3f27_link.FV /\ gapAdjG (fr,3) c=a0 /\ a0<=1).
 { destruct c as [|c];[exfalso;lia|]. destruct fr;cbn;do 2 eexists;(split;[reflexivity|split;[discriminate|split;[reflexivity|lia]]]). }
 destruct Fc as (f2 & a0 & Fc & Nf & Ea & A1). rewrite Fc,Ea in M1.
 set (fb:=match f2 with lin3f27_link.F1=>true | _=>false end).
 assert (M0:funding mg fb P (q+c-a0) 3 e1) by (unfold fb,stateG in *;cbn [fst snd] in M1;destruct f2;[exact M1|exact M1|congruence]).
 destruct (lin3xs6_z_v13_scan.rewind_v d r (S x) Ok mg (S x) (x/2) (S a) ltac:(unfold rOK in R0;lia) (le_n _) Gd fb (q+c-a0) e1 ltac:(lia)
   ltac:(rewrite Sa,Nat.mul_succ_l;lia) M0) as (o1 & l1 & e2 & y1 & Run2 & M2 & Sz & D1).
 rewrite Sa,Nat.mul_succ_l in Sz.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite Fld.
 assert (Ar:lin3ya8_z_xu3_core.frontX 1 mg P y1 e2).
 { unfold lin3ya8_z_xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S x) (x/2))%bool;cbn [lin3xs6_z_v13_scan.endF] in M2;[right|left];exact M2. }
 assert (Gr:lin3xw4b_read.growT P b<=4*P+13) by (unfold lin3xw4b_read.growT;destruct b;lia).
 destruct (lin3xw4b_read.train_slot P (dh d) y (proj1 R) (proj1 (proj2 R)) (proj1 (proj2 Pl)) H2 J W Hs Hi5 (conj Y0 X9) Dp mg g b y1 e2 R0 R1 Dr ltac:(lia) ltac:(lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 do 3 eexists. exists (y1+lin3xw4b_read.growT P b).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[rewrite <-Ff;exact M3|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers. rewrite D1,D2. reflexivity.
Qed.
End Train.
