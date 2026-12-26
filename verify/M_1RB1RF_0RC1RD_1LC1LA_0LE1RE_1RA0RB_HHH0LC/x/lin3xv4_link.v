From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e227_upper lin3e257_budget lin3e41_tow lin3e573_order lin3e594_prefix lin3e659_bound lin3e714_train lin3e716_iter lin3e717_paid lin3e725_tag lin3e727_six lin3e729_slots lin3e766_roll lin3e93_sweep lin3f10_guard lin3f27_fold lin3f27_link lin3h97_link lin3h97_row lin3h97_scan lin3i03_meter lin3i03_scan lin3i42_link lin3i42_low lin3i44_tape lin3r_rules lin3v11_tie lin3v11_tierows lin3v13_link lin3x92_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
From L3 Require Import lin3v11_tie lin3v11_tierows lin3v13_link lin3x92_scan.
Local Open Scope nat_scope.
From L3 Require lin3e331_unit lin3xb7_link lin3xk6_cut lin3x29_debris lin3x11_rowm.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3xe3_bottom lin3e38_sz lin3e9_unit lin3e40_x lin3xv4_visit lin3xv4_read lin3xt2_read lin3xt2_even lin3e42_fast lin3e695_drop lin3e695_turn lin3e665_align lin3e318_three lin3e664_prefix lin3e570_row lin3e729_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e663_rate lin3e664_head lin3e675_zero lin3e716_rear lin3e675_drop lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3xe3_num lin3i49_form lin3i41_prices lin3e735_fee lin3e525_tick lin3e722_place lin3f27_link lin3e39_inst lin3e39_sz.
Local Notation AP := lin3e9_unit.AP.
(* lin3xv4_link (stage lin3xv4, CLASS A): THE REGISTER WALKS A ROW WHOSE DATE LEANED, any row (d,r) with level coefficient lamT i, date x of ANY parity, last date m.  No row name, no level.
   walkB          : one or more rows as a map B of runs, in the form of lin3xb7_link.linkOK (size growth g, n rows)
   leanDate       : the numbers of the row.  Price at the half marker of the date: AP < price <= 10.66 X; at an even date also price >= 8.67 X (below that the climber merges: another shape); later dates keep marker 0
   layers         : the later dates are ordinary paid layers (lin3v13_scan.guardsV from S x, first contact at the half marker x/2)
   lean_walk      : arrival with any front of residue 3; exit FV (x = 1, 2 mod 4) or F1 (x = 3, 0 mod 4), residue 3, margin one more; the growth is at most rowGrow of the same row with its date paid *)
Definition walkB mg P (f f':gfront) (lo hi g n:nat) (B:list run->list run) : Prop := forall q s,
 lo+2*n<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\ stateG (mg+Z.of_nat n) (liftP n P) f' q' e /\ q<=q'+2*n /\ q'<=q+g /\ forall T,den (B T) 0inf=obj (den T 0inf).
Definition leanDate d r (x m i:nat) : Prop := let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat (dP d))%Z in
 lin3e42_fast.RegA (dP d) /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x m /\ S x<m /\ 12<=x /\
 (dM d<y)%Z /\ (AP (dP d)<y)%Z /\ (100*y<=1066*X)%Z /\ (x mod 2=0 -> (867*X<=100*y)%Z) /\
 0<wideMarker d r (m-1) /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition leanFront (x:nat) : lin3f27_link.front := match x mod 4 with 1 | 2 => lin3f27_link.FV | _ => lin3f27_link.F1 end.
Section Lean.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis H : leanDate d r x m i.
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
Lemma low_band : (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Proof. pose proof band as B. pose proof (proj1 (proj1 (proj1 H))) as Bg. destruct forms as (A & T & S0). lia. Qed.
Lemma even_over : x mod 2=0 -> 976<=P /\ (lin3xe3_num.overrun P y<=0)%Z.
Proof.
 intro E. pose proof (proj1 (proj1 H)) as R. split;[exact (proj1 R)|]. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). specialize (A E). destruct forms as (_ & T & S0).
 unfold lin3xe3_num.overrun. destruct (lin3exi_bottom.size_facts P (proj1 R)) as (w & _ & _ & _ & _ & _ & Sx). rewrite Sx,p4_eq. lia.
Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof.
 destruct H as (_ & _ & _ & Rd & Jm & _). destruct (Rd ltac:(lia)) as (_ & _ & _ & _ & Li & Mk).
 destruct (proj2 (lin3e695_drop.aligned_drop d y Li (Mk x (x/2) (le_n _) (le_n _)) band)) as (B1 & B2 & _). exact (conj B1 B2).
Qed.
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
(* the slot the lean leaves is one the register reads *)
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=leanFront x.
Proof.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & _ & Hi & Ev & _ & Early & _). destruct (Rd ltac:(lia)) as (_ & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big.
 destruct phase as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x R D4 L2 S3 Es Early) as (Bg & Fb).
 destruct forms as (Fa & Ft & S0). pose proof band as (By & By').
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _ & _ & Sx).
 assert (Mo:(256*p4 P<=p4 (Pnx P))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold Pnx;lia. }
 pose proof (p4_eq P) as E4. rewrite <-Ew. rewrite <-E4 in *.
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - rewrite Nat.add_0_r in Es. pose proof (lin3i49_form.ret_cut d r j 0 ltac:(lia)) as E. rewrite Nat.add_0_r,<-Es,lin3i41_prices.fields_none in E. rewrite E in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as ((A1 & A2) & _). destruct A1 as (A3 & A4).
   split;[lia|]. split;[exact A2|]. unfold leanFront. rewrite Em. reflexivity.
 - assert (E1:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 1) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   rewrite (lin3e767_fund.phase_one d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+1) with ((5+2*j)*2) by lia;apply Nat.Div0.mod_mul). specialize (Ev E2).
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A3). injection Fb as Rn.
   split;[lia|]. split;[|unfold leanFront;rewrite Em;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[exact A3|exact Rn].
 - pose proof (lin3i49_form.ret_cut d r j 2 ltac:(lia)) as E. rewrite <-Es,(lin3i41_prices.fields_word d r j L2) in E.
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   pose proof (lin3xt2_even.middle_big P _ R Eb) as Mb. pose proof (lin3e735_fee.middle_price P _ R D4 Eb) as (Mc & _).
   rewrite E in Bg,Fb|-*. cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & (A3 & A4) & A5 & A6 & A7).
   pose proof (lin3e38_sz.KR_R _ Rs) as K1. pose proof (lin3e38_sz.UK_R _ Rs) as U1. pose proof (lin3e38_sz.L_A _ Rs) as L1.
   rewrite <-E4 in L1. split;[change (lin3h24_two.ownOf P) with (lin3e735_fee.middleFee P);lia|].
   split;[exact (conj A4 (conj A5 (conj A6 A7)))|unfold leanFront;rewrite Em;reflexivity].
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+3) with ((6+2*j)*2) by lia;apply Nat.Div0.mod_mul). specialize (Ev E2).
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6 & A7)).
   split;[lia|]. split;[|unfold leanFront;rewrite Em;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[lia|exact (conj A4 (conj A5 (conj A6 A7)))].
Qed.
Theorem lean_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Pnx P+39<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (leanFront x,3) lo hi (rowGrow d r x m) 1 (lin3xv4_visit.leanRow d r x m).
Proof.
 intros R0 R1 Lo Hi q s Q St.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & _ & Hb & _ & Last & _ & Cl). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _).
 pose proof (proj1 (proj1 R)) as Big. pose proof half_le as Hx. pose proof slot_ok as Sl.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 pose proof layers as Gd. pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 unfold rowGrow in *. unfold lin3xv4_visit.leanRow,lin3e766_roll.afterPasses.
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
 destruct (lin3v13_scan.rewind_v d r (S x) Ok mg (S x) (x/2) (S a) ltac:(unfold rOK in R0;lia) (le_n _) Gd fb (q+c-a0) e1 ltac:(lia)
   ltac:(rewrite Sa,Nat.mul_succ_l;lia) M0) as (o1 & l1 & e2 & y1 & Run2 & M2 & Sz & D1).
 rewrite Sa,Nat.mul_succ_l in Sz.
 destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb].
 destruct Sl as (Gg & Rs & Ff).
 assert (Ar:lin3xt2_read.arrives P mg y1 e2).
 { unfold lin3xt2_read.arrives. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S x) (x/2))%bool;cbn [lin3v13_scan.endF] in M2;[right|left];exact M2. }
 destruct (lin3xv4_read.read_lean P _ y G Big low_band Hb N3 N4 Gg mg sa sb y1 e2 R0 R1 Rs ltac:(lia) ltac:(lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 assert (Gr:lin3xv4_read.growL P sa sb<=4*P+11) by (unfold lin3xv4_read.growL;destruct sa,sb;lia).
 do 3 eexists. exists (y1+lin3xv4_read.growL P sa sb).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[rewrite <-Ff;exact M3|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers. rewrite D1,D2. reflexivity.
Qed.
End Lean.
