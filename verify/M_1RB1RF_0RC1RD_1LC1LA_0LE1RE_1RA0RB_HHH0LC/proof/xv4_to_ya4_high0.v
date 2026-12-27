(* 21 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e16_to_e16_chk e17_to_f74_low
 e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start
 e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e26_to_e485_digits e27_to_xv8_fall e305_to_e311_small e307_to_xi2_seed e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge
 e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e522_to_e566_weight
 e547_to_h17_limit e549_to_i12_two e565_to_exv_law e569_to_e597_land e570_to_e617_path e585_to_e684_depth e586_to_e762_edge e601_to_zh2_arm
 e644_to_e648_wide e645_to_e665_all e645_to_x17_dig e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e652_to_i37_row e674_to_i47_put
 e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e714_to_x04_gap e725_space_to_space e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly
 e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e764_to_xy4_read e766_to_xt2_walk e772_to_xu8_three
 e774_to_xf2_cut e774_to_xu8_good e774_to_xy4_slot2 e775_law_to_law e775_to_xu2_fall e786_to_v10_fold e83_to_e89_tokj ex4_to_xv5_root ex7_to_xu3_back
 exi_to_exk_root exk_to_xt9_core exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i02_to_v14_face
 i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face i12_to_w12_guards i47_to_v14_pinchs v06_to_v06_dates v15_to_x01_empty
 v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg w14_to_xf5_mark w22_to_xh1_guard w24_to_xs9_two w27_to_xt0_tall w41_to_xt7_root x07_to_x29_debris
 x11_to_xv9_layers x11_to_xx1_num xd0_to_zg_restnum xe2_to_xs4_rows xf1_to_xz3_deep xi2_to_xt2_prod xi2_to_xu0_walk xs7_to_xw4_visit xv7_to_ya4_miss1
 xv9_to_xw4b_read xz1_to_zg_row ya6_one_to_three.
From L3 Require lin3ya6_gone.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation topOK := lin3xs4_product.topOK.

Module lin3xv4_link.
(* The register walks a row whose date leaned, any row (d,r) with level coefficient lamT i, date x of any parity, last date m.  No row name, no level.
   walkB          : one or more rows as a map B of runs, in the form of lin3xb7_link.linkOK (size growth g, n rows)
   leanDate       : the numbers of the row.  Price at the half marker of the date: AP < price <= 10.66 X; at an even date also price >= 8.67 X (below that the climber merges: another shape); later dates keep marker 0
   layers         : the later dates are ordinary paid layers (lin3v13_scan.guardsV from S x, first contact at the half marker x/2)
   lean_walk      : arrival with any front of residue 3; exit FV (x = 1, 2 mod 4) or F1 (x = 3, 0 mod 4), residue 3, margin one more; the growth is at most rowGrow of the same row with its date paid *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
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
Lemma core : lin3zg_row.rowCore d r x i.
Proof.
 destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _). cbv zeta in A7,A8,A9. pose proof (lin3zg_row.forms _ A1) as (Fa & Ft & S0).
 assert (Y0:(0<=y)%Z) by (clear - A8 Fa Ft S0;lia). assert (Yt:(y<tollL P)%Z) by lia.
 exact (conj A1 (conj A2 (conj A3 (conj (fun _=>A4 ltac:(lia)) (conj A6 (conj A7 (conj Y0 Yt))))))).
Qed.
Local Notation half_le := (lin3zg_row.half_le x).
Local Notation forms := (lin3zg_row.forms _ (proj1 core)).
Lemma band : (AP P<y<tollL P)%Z.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & B & _). destruct forms as (_ & T & S0). lia. Qed.
Lemma low_band : (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Proof. exact (lin3zg_row.low_band d r x i core (proj1 band)). Qed.
Lemma even_over : x mod 2=0 -> 976<=P /\ (lin3xe3_num.overrun P y<=0)%Z.
Proof.
 intro E. pose proof (proj1 (proj1 H)) as R. split;[exact (proj1 R)|]. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). specialize (A E). destruct forms as (_ & T & S0).
 unfold lin3xe3_num.overrun. destruct (lin3exi_bottom.size_facts P (proj1 R)) as (w & _ & _ & _ & _ & _ & Sx). rewrite Sx,p4_eq. lia.
Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof. exact (lin3zg_row.drop_nums d r x i core (proj1 band)). Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof. destruct H as (_ & _ & _ & _ & Jm & X). exact (lin3zg_row.layers d r x i core m Jm ltac:(tauto)). Qed.
(* the slot the lean leaves is one the register reads *)
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=leanFront x.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _ & Ev & _ & Ea & _). pose proof (lin3zg_row.slot_ok d r x i core A Ev Ea) as S.
 destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct S as (A1 & A2 & A3 & _). exact (conj A1 (conj A2 A3)). Qed.
Theorem lean_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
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
 assert (Sb:savedCount d r x (x/2) (S (S a))=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;(clear - Et' Jm X12;lia)).
 rewrite Sa in Sv|-*. rewrite Sb in *. rewrite !Nat.mul_succ_l in Hi|-*.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. destruct Tg as [Len Tg].
 set (c:=wideMarker d r (m-1)) in *. clearbody c.
 assert (Q64:64<=q) by (unfold Pnx in Lo;lia).
 destruct (gaps_G mg P (fr,3) _ q s R0 ltac:(clear - Big;lia) Tg Q64 ltac:(rewrite Len;(clear - Big Hi Jm Last Q Sv;lia)) ltac:(rewrite Len;destruct c;cbn;[exact I|destruct fr;cbn;auto]) St) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (trainM_ok _ _ _ E1) as Run1.
 assert (Fc:exists f2 a0,gapsG (fr,3) c=(f2,3) /\ f2<>lin3f27_link.FV /\ gapAdjG (fr,3) c=a0 /\ a0<=1).
 { destruct c as [|c];[exfalso;lia|]. destruct fr;cbn;do 2 eexists;(split;[reflexivity|split;[discriminate|split;[reflexivity|(clear;lia)]]]). }
 destruct Fc as (f2 & a0 & Fc & Nf & Ea & A1). rewrite Fc,Ea in M1.
 set (fb:=match f2 with lin3f27_link.F1=>true | _=>false end).
 assert (M0:funding mg fb P (q+c-a0) 3 e1) by (unfold fb,stateG in *;cbn [fst snd] in M1;destruct f2;[exact M1|exact M1|congruence]).
 destruct (lin3v13_scan.rewind_v d r (S x) Ok mg (S x) (x/2) (S a) ltac:(unfold rOK in R0;(clear - R0;lia)) (le_n _) Gd fb (q+c-a0) e1 ltac:(clear - A1 Jm Last Q64;lia)
   ltac:(rewrite Sa,Nat.mul_succ_l;(clear - Big Ea Hi Jm Last Q Q64;lia)) M0) as (o1 & l1 & e2 & y1 & Run2 & M2 & Sz & D1).
 rewrite Sa,Nat.mul_succ_l in Sz.
 destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb].
 destruct Sl as (Gg & Rs & Ff).
 assert (Ar:lin3xt2_read.arrives P mg y1 e2).
 { unfold lin3xt2_read.arrives. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S x) (x/2))%bool;cbn [lin3v13_scan.endF] in M2;[right|left];exact M2. }
 destruct (lin3xv4_read.read_lean P _ y G Big low_band Hb N3 N4 Gg mg sa sb y1 e2 R0 R1 Rs ltac:(clear - A1 Big Jm Last Lo Q Q64 Sv Sz;lia) ltac:(clear - Ea Hi Jm Last Q Q64 Sz;lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 assert (Gr:lin3xv4_read.growL P sa sb<=4*P+11) by (unfold lin3xv4_read.growL;destruct sa,sb;(clear - Big Jm X12;lia)).
 do 3 eexists. exists (y1+lin3xv4_read.growL P sa sb).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[rewrite <-Ff;exact M3|]. split;[lia|]. split;[(clear - Ea Gr Jm Last Q64 Sz;lia)|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers. rewrite D1,D2. reflexivity.
Qed.
End Lean.
End lin3xv4_link.

Module lin3xv4_state.
(* The row states of lin3xu0_state plus one, Lean: the row's date asks a price between 8 and 10.66 tops (at an even date from 8.67 tops). A leaned row is
   not a rowD (its train has another size), so a list of rows is read as a map of runs (erowB), and a link is lin3xv4_link.walkB. LeanF k j is what the
   numbers of a leaning row j satisfy; its front afterwards is leanNext (FV at dates 1, 2 mod 4; F1 at dates 3, 0). *)
Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link
 lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row lin3w11_rows lin3w11_tests lin3w12_level lin3w48_fast lin3xe2_rows lin3w48_pow
 lin3w11_mass lin3xu0_state.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation walkB := lin3xv4_link.walkB.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation run := lin3b2_rle.run.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund
 lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Inductive estate := Reg (st:rstate) | Lean.
Section WidthS.
Definition LeanF k j : Prop := let d:=rD k j in let r:=rR k j in let x:=rU k j in let m:=rM k j in let y:=rowPrice d r x in let X:=(4^Z.of_nat (dP d))%Z in
 S x<m /\ 12<=x /\ (8*X<=y)%Z /\ (100*y<=1066*X)%Z /\ (x mod 2=0 -> (867*X<=100*y)%Z) /\ 0<wideMarker d r (m-1).
Definition eFact k j (st:estate) : Prop := match st with Reg s => Fact k j s | Lean => LeanF k j end.
Definition erowB k j (b:bool) (st:estate) (T:list run) : list run := match st with
 | Reg s => rowsRuns [rowV k j b s] T | Lean => lin3xv4_visit.leanRow (rD k j) (rR k j) (rU k j) (lim k j b) T end.
Definition erowG k j (b:bool) (st:estate) : nat := match st with Reg s => rowsGrow [rowV k j b s] | Lean => rowGrow (rD k j) (rR k j) (rU k j) (lim k j b) end.
Definition leanNext (U:Z) : lin3f27_link.front := if ((U mod 4=?1)%Z || (U mod 4=?2)%Z)%bool then FV else F1.
Definition enextS (f:lin3f27_link.front) (U:Z) (st:estate) : lin3f27_link.front := match st with Reg s => nextS f U s | Lean => leanNext U end.
Definition eCarry (st:estate) : bool := match st with Reg s => isCarry s | Lean => false end.
Lemma next_lean x U : Z.of_nat x=U -> lin3xv4_link.leanFront x=leanNext U.
Proof.
 intros <-. unfold lin3xv4_link.leanFront,leanNext. replace (Z.of_nat x mod 4)%Z with (Z.of_nat (x mod 4)) by (rewrite Nat2Z.inj_mod;reflexivity). pose proof (Nat.mod_upper_bound x 4 ltac:(lia)).
 destruct (x mod 4) as [|[|[|[|a]]]];try reflexivity. exfalso;lia.
Qed.
(* Walks compose, and a link of the older form is a walk. *)
Lemma lift_add n1 : forall n2 P,liftP n2 (liftP n1 P)=liftP (n1+n2) P.
Proof. induction n1 as [|a IH];intros n2 P;[reflexivity|]. exact (IH n2 (Pnx P)). Qed.
Theorem walk_app mg P f f1 f2 lo lo1 hi g1 g2 n1 n2 B1 B2 : lo1=lo+2*n2 -> walkB mg P f f1 lo1 hi g1 n1 B1 -> walkB (mg+Z.of_nat n1)%Z (liftP n1 P) f1 f2 lo (hi+g1) g2 n2 B2 ->
 walkB mg P f f2 lo hi (g1+g2) (n1+n2) (fun T=>B1 (B2 T)).
Proof.
 intros -> W1 W2 q s Q H. destruct (W1 q s ltac:(lia) H) as (o1 & l1 & e1 & q1 & R1 & M1 & A1 & A2 & D1).
 destruct (W2 q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & R2 & M2 & C1 & C2 & D2).
 do 3 eexists. exists q2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 R2)|].
 split;[rewrite <-lift_add;replace (mg+Z.of_nat (n1+n2))%Z with (mg+Z.of_nat n1+Z.of_nat n2)%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. intro T. rewrite D1,D2. reflexivity.
Qed.
Theorem link_walk mg (w:lin3f27_fold.rowD) f f' lo hi : let P:=let '(d,_,_,_,_):=w in dP d in linkAt mg w f f' -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowsGrow [w]+4<=limit P ->
 walkB mg P f f' lo hi (rowsGrow [w]) 1 (rowsRuns [w]).
Proof.
 destruct w as [[[[d r] u] m] v]. intros P L Lo Hi. subst P. cbn [lin3f27_fold.rowsGrow] in Hi|-*. rewrite Nat.add_0_r in *.
 pose proof (L f' lo hi [] ltac:(cbn [length];lia) Hi (lin3xb7_link.link_rows _ _ _ _ _ [] Logic.I)) as K.
 intros q s Q H. destruct (K q s Q H) as (o & l & e & q' & R & M & A1 & A2 & _ & D). exists o,l,e,q'.
 split;[exact R|]. split;[exact M|]. split;[exact A1|]. split;[cbn [lin3f27_fold.rowsGrow] in A2;rewrite Nat.add_0_r in A2;exact A2|exact D].
Qed.
Lemma walk_none mg P f lo hi : walkB mg P f f lo hi 0 0 (fun T=>T).
Proof.
 intros q s Q H. pose proof (lin3xb7_link.link_rows mg P f lo hi [] Logic.I q s ltac:(cbn [length];lia) H) as (o & l & e & q' & R & M & A1 & A2 & _ & D).
 exists o,l,e,q'. split;[exact R|]. split;[exact M|]. split;[exact A1|]. split;[exact A2|exact D].
Qed.
(* The new state. *)
Section Sound.
Variables (k j:nat).
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Theorem lean_date m : LeanF k j -> rM k j<=m -> 0<wideMarker d r (m-1) -> lin3xv4_link.leanDate d r (rU k j) m (S j).
Proof.
 intros (Jm & Bg & Lo & Hi & Ev & Last) Lm Lm1. pose proof (lin3xu0_row.row_reg k j K J) as Rg. pose proof (proj1 Rg) as Rs0.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. assert (X0:(0<4^Z.of_nat (dP d))%Z) by (apply Z.pow_pos_nonneg;lia).
 unfold lin3xv4_link.leanDate. cbv zeta.
 split;[exact Rg|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact (lin3xu0_row.row_ready k j K J ltac:(lia))|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[exact Hi|]. split;[exact Ev|]. split;[exact Lm1|].
 split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3ya2_lean.row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia)).
Qed.
End Sound.
(* Any list of row states. *)

Fixpoint erowsG k (j:nat) (b:bool) (us:list (Z*estate)) : nat := match us with nil => 0 | (_,st)::us' => erowG k j b st+erowsG k (S j) (eCarry st) us' end.
Fixpoint eFacts k (j:nat) (us:list (Z*estate)) : Prop := match us with nil => True | (U,st)::us' => eFact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\ eFacts k (S j) us' end.

End WidthS.
End lin3xv4_state.

Module lin3xv4_pass.
(* The entry passes rows four and up, each quiet, spent or leaning.
   coreE : one row, any index;  descentE : rows 2 .. z+2 -> the entry reaches row three with the runs erowsB k 2 false us R. *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e642_pay lin3e642_call
 lin3e565_seed lin3e644_transfer lin3e647_price lin3e641_seed lin3e565_tail lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e650_pair
 lin3e648_initial lin3e648_rules lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e763_chain
 lin3e763_facts lin3e764_frame lin3e764_clock lin3e653_site lin3e617_path lin3e729_row lin3e766_view lin3e766_roll lin3e765_back lin3e766_base
 lin3e767_four.
Local Notation ud := lin3xe2_rows.ud.
Local Notation md := lin3xe2_rows.md.
Local Notation eCarry := lin3xv4_state.eCarry.
Local Notation eFact := lin3xv4_state.eFact.
Local Notation erowB := lin3xv4_state.erowB.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow lin3e437_six.secondD lin3e35_kap.P0K lin3e554_source.initialUpper.
Section Core.
Variables (n i:nat).
Let k := level n.
Hypothesis K : 6<=k.
Hypothesis Ik : i+7<=k.
Let d := profile k i.
Let r := amount k i.
Theorem coreE D R c y st u m :
 md k i=m -> ud k i=u ->
 walkingVisits (dP d) (rowIn d r) m (callerState n D d r) ->
 priceStop d r m u -> readyRow d r (3+i) u m -> 9<=u ->
 (forall l,l<=thirdLength u -> lin3e583_block.routePaid d r l) ->
 (forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l) ->
 eCarry st=false -> eFact k (S (S i)) st ->
 callerState n D d r R u y c -> returnedRow d r u y [] ->
 exists dst,c -[tm]->* dst /\ callerState n D d r (erowB k (S (S i)) false st R) m [] dst.
Proof.
 intros Em Eu Walk Stop Ready U9 Route Fund Nc F Start Out. destruct st as [s|].
 - exact (lin3xu8_pass.pass_core n i K Ik D R c y s u m Em Eu Walk Stop Ready U9 Route Fund Nc F Start Out).
 - cbn [lin3xv4_state.eFact] in F. pose proof F as (Jm & _ & _ & _ & _ & Last).
   pose proof (lin3xv4_state.lean_date k (S (S i)) K ltac:(lia) (lin3xu0_row.rM k (S (S i))) F (le_n _) Last) as Ld.
   pose proof (lin3xv4_link.band _ _ _ _ _ Ld) as Bd. pose proof (lin3xv4_link.even_over _ _ _ _ _ Ld) as Ev.
   pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ld))))))) as Ov.
   change (lin3xu0_row.rD k (S (S i))) with d in Bd,Ev,Ov. change (lin3xu0_row.rR k (S (S i))) with r in Bd,Ev,Ov.
   rewrite (lin3xu0_row.up_date k i),Eu in Jm,Bd,Ev,Ov. rewrite (lin3xu0_row.up_dead k i),Em in Jm.
   destruct (lin3xv4_visit.lean_visit _ d r (3+i) u m R y c (clock_flexible _ _ _ _) Walk ltac:(lia) Ready Ov Bd Ev U9 Start Out) as (dst & Run & At).
   exists dst. split;[exact Run|]. cbn [lin3xv4_state.erowB]. unfold lin3xu0_state.lim. rewrite (lin3xu0_row.up_date k i),(lin3xu0_row.up_dead k i),Em,Eu. exact At.
Qed.
End Core.
End lin3xv4_pass.

Module lin3xv4_prod.
Import List lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules
 lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter lin3xt2_prod.
Local Notation profile := lin3e584_row.profile.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation walkM := lin3xv4_link.walkB.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Section Product.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Definition RowsL (f:lin3f27_link.front) (B:list run->list run) : Prop := exists gr b fl,fl<>lin3f27_link.FV /\ 16*gr<=16*rowsGrow (lin3i48_shape.rowsOf k z)+T /\
 forall lo hi,Z.to_nat (13+Z.of_nat z-536870912)+(T+39)<=lo -> hi+2*gr+4<=limit (Pnx P) -> walkM 10%Z (Pnx P) (f,3) (fl,b) lo hi gr (3+z) B.
Definition EntryL (R:rootG) (B:list run->list run) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> lin3v05_end.entW n0 z src ->
 exists c X,src -[tm]->+ c /\ topOK n0 z X /\ siteR n (rearG n0 R (B X)) c.
Theorem product_levelL mm R B :
 k=z+7 -> StopOK n z mm -> WalkG n0 mm R -> EntryL R B -> RowsL (gF R) B ->
 forall src:Q*tape,c0 -[tm]->+ src -> lin3v05_end.entW n0 z src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros Kz (M & fr & qe & h & Lv & Sz) (U0 & Uq & dh & D1 & D2 & Wk0) En (gr & b & fl & Nfl & Gz & Lk) src Start Nx.
 destruct (En src Start Nx) as (c & X & Run0 & Top & Site).
 destruct Sz as (Nf & Hh' & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof (lin3i08_join.root_scale k) as Ed.
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 assert (At:exists mid,c -[tm]->+ mid /\ lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 P fr (qe+savedCount d r (gU R) (gH R) (mm-gU R)))
   (den (rearAfter d r (gU R) (gH R) (mm-gU R) (gB R (B X)))) mid).
 { destruct Lv as [(-> & LP)|(-> & _ & LP)];destruct (LP _ c Site) as (mid & Run & At);exists mid;(split;[exact Run|]);unfold rearG in At.
   - replace (S q-gU R) with (S (q-gU R)) by lia.
     replace (savedCount d r (gU R) (gH R) (S (q-gU R))) with (wideMarker d r q) by (unfold savedCount;replace (gU R+(q-gU R)) with q by lia;reflexivity). exact At.
   - match type of At with context[lin3e716_rear.putRear _ _ _ _ (rearAfter _ _ ?a ?m _ ?B0)] => destruct (lin3i47_put.put_rear d r a m q B0 ltac:(lia)) as (Ew & Es) end.
     rewrite Es,<-Ew. exact At. }
 destruct At as (mid & Run1 & At).
 set (g:=lin3xt2_prod.walkB n0 dh R) in *.
 pose proof (fun q' lo hi=>lin3xs4_product.band n z qe (gU R) mm dh (turnsLeft (S n) h) (gr) q' Kz U0 ltac:(lia) Mm D1 D2 Gz V1 V2 Q1 Q2 lo hi) as Bd. cbv zeta in Bd.
 change (dh*(dP d+3)+gU R+3*dP d+12) with g in Bd.
 destruct (Bd (qe+g+gr)) as (_ & Bh);[unfold g,lin3xt2_prod.walkB;change (dP d) with P;pose proof (Nat.mul_le_mono_r _ _ (P+3) D1);lia|apply le_n|].
 destruct (lin3w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;clear;lia)) as LM.
 assert (PT:P<=T) by (clear - Rf;unfold Pnx in *;lia).
 set (sc:=savedCount d r (gU R) (gH R) (mm-gU R)) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,q2<=qe+g+gr /\ qe+(mm-gU R)*(P+3)<=q2+2*(3+z)+1 /\
   lin3i42_link.stateG (10+Z.of_nat ((3+z))) (lin3f27_fold.liftP ((3+z)) (Pnx P)) (fl,b) q2 e).
 match type of At with lin3i03_meter.metAt _ _ _ (den ?B0) _ =>
  assert (St:forall s,lin3h97_link.frontS 9 P fr (qe+sc) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\ den B0 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Wk0 fr qe s Nf ltac:(clear - S1 Rf;lia) ltac:(fold g;clear - Bh Lu Rf;unfold Pnx in Rf;lia) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & B1 & B1' & B2 & Dn1). fold g in B1'.
   destruct (Lk (qe-(2*(3+z)+1)) (qe+g) ltac:(clear - S1;lia) ltac:(clear - Bh Lu LM S1;lia) q1 e1 ltac:(clear - B1 B1' S1;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & Y1 & Y2 & Dn2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[clear - Y2 B1';lia|]. split;[clear - B2 Y1;lia|exact M2].
   - cbv beta. rewrite Dn1,Dn2. reflexivity. }
 destruct (lin3i03_meter.met_step M (S n) _ Qe _ (den X) mid St At) as (e & Run2 & (e0 & We & G0 & t & (q' & Hi & Lo & Fe) & Rp & Ec & Mt)).
 assert (End:lin3i44_tape.atGM M (S n) (10+Z.of_nat ((3+z))) (lin3f27_fold.liftP ((3+z)) (Pnx P)) (fl,b) q' X e).
 { exists e0,We,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))). }
 rewrite lin3i48_shape.scale_top in End. replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by (clear;lia).
 pose proof (Bd q' Lo Hi) as Qb.
 pose proof (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run0 Run1) Run2) as Run.
 destruct (Top M q' b fl e Nfl Qb Cap (progress_trans _ _ _ _ Start Run) End) as (dst & Go & N).
 exists dst. split;[exact (progress_trans _ _ _ _ Run Go)|exact N].
Qed.

(* The size bound for any list of row states. *)
Fixpoint ecosts (j:nat) (b:bool) (us:list (Z*lin3xv4_state.estate)) : nat := match us with nil => 0 | (_,st)::us' => lin3xu0_level.cost k j b+ecosts (S j) (lin3xv4_state.eCarry st) us' end.
Lemma egrow us : 6<=k -> forall j b,lin3xv4_state.eFacts k j us -> lin3xv4_state.erowsG k j b us<=rowsGrow (List.map (lin3xu0_level.oldV k) (List.seq j (length us)))+ecosts j b us.
Proof.
 intro K. induction us as [|[U st] us IH];intros j b F;[apply Nat.le_0_l|]. cbn [lin3xv4_state.eFacts] in F. destruct F as (F0 & _ & _ & F).
 cbn [lin3xv4_state.erowsG length List.seq List.map ecosts]. pose proof (IH (S j) (lin3xv4_state.eCarry st) F) as B.
 change (lin3xu0_level.oldV k j::List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))) with ([lin3xu0_level.oldV k j]++List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))).
 rewrite lin3xe2_rows.grow_app.
 assert (A:lin3xv4_state.erowG k j b st<=rowsGrow [lin3xu0_level.oldV k j]+lin3xu0_level.cost k j b).
 { destruct st as [s|];[exact (lin3xu0_level.rowV_grow k j b s K F0)|]. cbn [lin3xv4_state.erowG]. unfold lin3xu0_level.oldV,lin3xu0_state.lim,lin3xu0_level.cost. cbv zeta. rewrite lin3xu0_level.grow_one.
   destruct (lin3xu0_row.date_stop k j K) as (Le & _). destruct b;[exact (lin3xu0_level.raise_grow _ _ _ _ Le)|rewrite Nat.add_0_r;apply le_n]. }
 lia.
Qed.
End Product.
End lin3xv4_prod.

Module lin3xv4_three.
(* Row three leans on the entry's way down (lin3e766_base.third_retry with the ordinary visit replaced by lin3xv4_visit.lean_visit).  Any runs R above it, for every level. *)
Import List lin3e221_loop lin3r_rules lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay lin3e642_call
 lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e650_root
 lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock
 lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner lin3e653_site lin3e617_path lin3e766_view lin3e766_roll.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow.
Theorem third_lean n R c :
 let k:=level n in let x:=horizonX k in let y:=horizonY k in
 6<=k -> lin3xv4_state.LeanF k 1 ->
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength y) [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (lin3xv4_state.erowB k 1 false lin3xv4_state.Lean R) dst.
Proof.
 intros k x y K Lf Start.
 pose proof Lf as (Jm & Bg & _ & _ & _ & Last).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 fold x y in X,Y.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 pose proof (root_limit n x K X) as V.
 pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as W.
 change (visits_left (k-6)<=thirdLength y) in W. pose proof (left_enough (k-6)).
 assert (Z0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (k-6)<=(y-9)/4) in W;lia).
 set (d:=desc (thirdData k 0)). set (r:=base (thirdData k 0)).
 assert (F:forall i,thirdDate (thirdLength y)<=i<y -> rowFund d r i).
 { intros i L. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   pose proof (proj1 (proj2 Y)). exact (proj2 (fund_regular k x y i ltac:(clear - K k;lia) X Y ltac:(clear - H0 L x y;lia)) (proj2 L)). }
 destruct (return_caller n (prefix1 k) d r y (profile k 0) (amount k 0) R [] c Z0 (third_limit n x y K X Y) F Start)
    as (v & z & Path & S0 & Row).
 assert (D:due ([]++[(secondD k,initialUpper k)]) (thirdLength x)) by exact (conj (link_paid _ _ _ A) I).
 assert (Walk:walkingVisits (dP d) (rowIn d r) (thirdLength x) (callerState n (prefix1 k) d r)).
 { refine (walking_clock n ([]++[(secondD k,initialUpper k)]) _ _ _ x K X _ D).
   change (thirdDate (thirdLength x)<=x). exact (proj1 (third_tail x ltac:(lia))). }
 assert (OK:readyRow d r 2 y (thirdLength x)).
 { change (readyRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 y (thirdLength x)).
   rewrite (start_regular k x ltac:(lia) X). exact (ready_third k x y K X Y). }
 pose proof (lin3xv4_state.lean_date k 1 K ltac:(clear -K;lia) (lin3xu0_row.rM k 1) Lf (le_n _) Last) as Ld.
 pose proof (lin3xv4_link.band _ _ _ _ _ Ld) as Bd. pose proof (lin3xv4_link.even_over _ _ _ _ _ Ld) as Ev.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ld))))))) as Ov.
 assert (Er:r=lin3xu0_row.rR k 1) by exact (start_regular k x ltac:(lia) X).
 change (lin3xu0_row.rD k 1) with d in Bd,Ev,Ov. change (lin3xu0_row.rU k 1) with y in Bd,Ev,Ov,Jm. change (lin3xu0_row.rM k 1) with (thirdLength x) in Jm. rewrite <-Er in Bd,Ev,Ov.
 destruct (lin3xv4_visit.lean_visit _ d r 2 y (thirdLength x) R z v (clock_flexible _ _ _ _) Walk
    ltac:(lia) OK Ov Bd Ev Z0 S0 Row) as (mid & Run & Out).
 assert (Eb:lin3xv4_visit.leanRow d r y (thirdLength x) R=lin3xv4_state.erowB k 1 false lin3xv4_state.Lean R) by (rewrite Er;reflexivity). rewrite Eb in Out.
 destruct (return_caller n [] _ _ x d r _ [] mid ltac:(clear - B x;lia) V
    (fun i I=>regular_paid3 k x i ltac:(clear - K k;lia) X (proj2 I)) Out) as (dst & w & Move & End & Fields).
 exists dst. split;[exact (evstep_trans _ _ _ _ Path (evstep_trans _ _ _ _ Run Move))|].
 exists w. exact (conj End Fields).
Qed.
End lin3xv4_three.

Module lin3xv4_two.
Import List lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules
 lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter lin3xt2_prod.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits lin3e554_source.initialUpper.
Section Product.
Variable (n0:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation Lean := lin3xv4_state.Lean.
Theorem lean_two R c : 6<=k -> lin3xv4_state.LeanF k 0 -> lin3e729_inner.beforeTwo n R c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (lin3xv4_state.erowB k 0 false Lean R) dst.
Proof.
 intros K Lf (z0 & Start & Row). pose proof (lin3e671_law.root_date k K) as F.
 pose proof (proj1 (lin3e668_law.final_bounds k C K F)) as J. pose proof (lin3e653_start.computed_second k K) as X.
 destruct (lin3e786_ready.second_ready k (lin3e653_start.horizonX k) (lin3e668_law.finalCall C) K X J) as [Stop Ready].
 pose proof Lf as (Jm & Bg & _ & _ & _ & Last).
 pose proof (lin3xv4_state.lean_date k 0 K ltac:(lia) (lin3xu0_row.rM k 0) Lf (le_n _) Last) as Ld.
 pose proof (lin3xv4_link.band _ _ _ _ _ Ld) as Bd. pose proof (lin3xv4_link.even_over _ _ _ _ _ Ld) as Ev.
 assert (Ov:(dM (lin3xu0_row.rD k 0)<lin3e570_row.rowPrice (lin3xu0_row.rD k 0) (lin3xu0_row.rR k 0) (lin3xu0_row.rU k 0))%Z) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ld))))))).
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (lin3xu0_row.rD k 0) with (lin3e437_six.secondD k) in *. change (lin3xu0_row.rR k 0) with (lin3e554_source.initialUpper k) in *. change (lin3xu0_row.rU k 0) with x in *. change (lin3xu0_row.rM k 0) with (S m) in *.
 assert (Begin:lin3e786_clock.endClock n C c R x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct (lin3xv4_visit.lean_visit (lin3e786_clock.endClock n C c) _ _ 1 x (S m) R z0 c (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking _ _ _ K F) ltac:(lia) Ready Ov Bd Ev ltac:(lia) Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact (lin3e786_rear.low_rear k C _ K F (proj2 Bd)).
Qed.
End Product.
End lin3xv4_two.

Module lin3xv4_entry.
(* The entry over a mixed list of rows, in which any row may lean, for every level k = z+7.
   PassL B : from the entry's caller state to row two's turn, the rows from three up leave the runs B R (a map, because a leaned row is not a rowD).
   two_top, two_map : the entry's run up to row two's turn over any B that passes. *)
Import lin3r_rules lin3e221_loop lin3e20_zone lin3e41_tow.
Local Notation profile := lin3e584_row.profile.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation windowRows := lin3e763_chain.windowRows.
Local Notation run := lin3b2_rle.run.
Section Entry.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Definition PassL (B:list run->list run) : Prop := forall R c,
 lin3e650_root.callerState n (windowRows k z) (profile k (S z)) (lin3e584_plan.amount k (S z)) R (lin3e765_back.indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (B R) dst.
(* The top's word, its tail and the range of its index, from either kind of entry. *)
Theorem two_top B (src:Q*tape) : PassL B -> lin3v05_end.entW n0 z src ->
 exists mid t u r w R,src -[tm]->+ mid /\ lin3e729_inner.beforeTwo n (B (runsZ T w R)) mid /\
  lin3f49_tail.tenFull k z w /\ lin3f29_tail.stableTail t u r k z R /\ lin3v17_cstep.WkI n z t u.
Proof.
 intros Ps Nx.
 destruct Nx as [(b & v & T0 & I & Bv & W)|(u & gd & W)].
 - assert (Zo:lin3e769_width.outputRoute z false<>lin3e756_wide.Early) by (clear;unfold lin3e769_width.outputRoute;destruct z as [|z'];discriminate).
   destruct (lin3f49_tail.history_v n b v _ _ z _ src Kz W Zo) as (c & R & w & P0 & C & Full & St).
   destruct (Ps _ c (lin3xu8_entry.ten_state n0 z Kz Z1 w R c C)) as (d2 & Run & At).
   exists d2,b,v. do 3 eexists. split;[exact (progress_evstep_trans _ _ _ _ P0 Run)|]. split;[exact At|]. split;[exact Full|]. split;[exact St|exact (or_introl Bv)].
 - assert (Af:lin3e690_price.affordable k z true u) by (destruct W as (_ & Bd');cbn [lin3e756_wide.band] in Bd';exact (proj1 (proj2 (proj2 Bd')))).
   pose proof (lin3i30_ice.ice_positive _ _ _ _ _ _ W) as U1.
   destruct ((lin3f49_tail.history_v (ic:=true)) n true u _ _ z Inner src Kz W ltac:(discriminate)) as (c & R & w & P0 & C & Full & St).
   destruct (Ps _ c (lin3xu8_entry.ten_state n0 z Kz Z1 w R c C)) as (d2 & Run & At).
   exists d2,true,(S u). do 3 eexists. split;[exact (progress_evstep_trans _ _ _ _ P0 Run)|]. split;[exact At|]. split;[exact Full|].
   split;[exact (lin3i30_ice.ice_stable_orig u _ k z R U1 St)|]. right. split;[reflexivity|]. exists u. exact (conj eq_refl Af).
Qed.
Theorem two_map B (src:Q*tape) : PassL B -> lin3v05_end.entW n0 z src ->
 exists mid X,src -[tm]->+ mid /\ topOK n0 z X /\ lin3e729_inner.beforeTwo n (B X) mid.
Proof.
 intros Ps Nx. destruct (two_top B src Ps Nx) as (mid & t & u & r & w & R & Run & At & Full & St & Bv).
 exists mid,(runsZ T w R). exact (conj Run (conj (lin3xs4_parts.top_step n0 z Kz Z1 Zb t u r w R Full St Bv) At)).
Qed.
End Entry.
End lin3xv4_entry.

Module lin3xw4_even.
(* A row at an even date x with an unpaid price, any price up to 10.66 X.  The price is a variable; what each band adds is how its visit falls.
   rowAt, evenRow : the premises; no last date, no slot marker, no strip.  rowAt True is enough for the layers; the fee asks x even and paid prices before x
   layers, saved : the later dates keep marker 0, and the walk of the row over any slot that a register reads (readS)
   slot_fee  : what the row pays into the slot at a date 2 or 0 mod 4 (feeOK)
   fall_fee, fall_reads : after any fallen register (lin3xw3_fall.fallen) the fee fits and the slot is read at every margin
   high_slot, low_slot  : the two sources of a slot: landing past AP, or price at most AP *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition rowAt (E:Prop) d r (x i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\
 (dM d<y)%Z /\ (0<=y)%Z /\ (100*y<=1066*X)%Z /\ E.
Definition evenRow d r (x i:nat) : Prop := rowAt (x mod 2=0 /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (lin3e570_row.rowPrice d r a))) d r x i.
Definition evenFront (x:nat) : lin3f27_link.front := match x mod 4 with 2 => lin3f27_link.F1 | _ => lin3f27_link.FV end.
Definition readS P mg f (S0:list run->list run) : Prop := exists gr,gr<=4*P+13 /\ 1<=gr /\ forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 mg P y s ->
 exists o l e,StepM s o l e /\ stateG (mg+1) (Pnx P) (f,3) (y+gr) e /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Local Notation scale := lin3e774_residue.scale.
Local Notation rN := lin3e105_skel.rN.
Lemma ap_pos P : lin3e38_sz.RegSz P -> (0<=AP P)%Z.
Proof. intro R. pose proof (lin3h78_wide.ap_form _ R). pose proof (lin3w11_rows.size_pow _ (proj1 R)). lia. Qed.
Section Even.
Context {E:Prop}.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : rowAt E d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Definition feeOK (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => (446*(scale P*scale P)<=Z.of_N g)%Z /\ rN g=3
 | Some gf => (exists b0 c0,g=lin3e271_full.train_cost P b0 c0 /\ lin3e722_price.earlyPrice P b0 /\ lin3e722_price.earlyPrice P c0) /\ rN g=1 /\ (scale P<=Z.of_N g)%Z /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Lemma core : lin3zg_row.rowCore d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _). exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (lin3zg_row.toll_of _ _ A1 A8)))))))). Qed.
Lemma high_slot : dh d<=P-1 -> lin3xw4_visit.landing P y -> exists a b G,lin3xu2_core.highSlot P y a b G.
Proof.
 intros Hw Ld. pose proof (lin3zg_row.old_intact d r x i core) as Old.
 pose proof H as (_ & _ & _ & _ & X12 & _). destruct (lin3zg_row.ready d r x i core (S x) ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct (lin3xw4_visit.row_scan d r x V Rp Du Li Mk Old ltac:(lia) ltac:(lia) Ld) as (Sc & LP & _).
 pose proof (lin3e669_align.floor_value d r x 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r x (proj1 V)) in A0. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3xu2_row.enter_row d (lin3e570_row.rowIn d r x) (lin3e594_prefix.saved d r x (x/2)) 0%N 0%N (Z.to_N (lin3e570_row.rowIn d r x+Z.of_N (lin3e9_unit.bOf (S P) 0))) Sc (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & a & b & G & _ & _ & Sl & _).
 rewrite LP in Sl. exists a,b,G. exact Sl.
Qed.
Lemma low_slot : dh d<=P-1 -> (y<=AP P)%Z -> exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof.
 intros Hw Ld. pose proof (lin3zg_row.old_intact d r x i core) as Old.
 pose proof H as (_ & _ & _ & _ & X12 & _). destruct (lin3zg_row.ready d r x i core (S x) ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct (lin3xx7_strip.row_scan d r x V Rp Du Old ltac:(lia) ltac:(lia) Ld) as (Sc & LP & _).
 pose proof (lin3e669_align.floor_value d r x 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r x (proj1 V)) in A0. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3xd0_row.cross_short d (lin3e570_row.rowIn d r x) (lin3e594_prefix.saved d r x (x/2)) 0%N 0%N (Z.to_N (lin3e570_row.rowIn d r x+Z.of_N (lin3e9_unit.bOf (S P) 0))) Sc (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & a & b & _ & E0 & CD & _).
 rewrite LP in CD. exists (lin3e15_ucls.ue (dcl d)),a,b. exact (conj E0 CD).
Qed.
End Even.
Notation half_le := lin3zg_row.half_le (only parsing).
Notation token_big := lin3zg_row.token_big (only parsing).
Notation forms d r x i H := (lin3zg_row.forms (lin3e41_tow.dP d) (proj1 (core d r x i H))) (only parsing).
Notation below d r x i H := (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (core d r x i H)))))))) (only parsing).
Notation ready d r x i H := (lin3zg_row.ready d r x i (core d r x i H)) (only parsing).
Notation marks d r x i H := (lin3zg_row.marks d r x i (core d r x i H)) (only parsing).
Notation old_intact d r x i H := (lin3zg_row.old_intact d r x i (core d r x i H)) (only parsing).
Notation phase d r x i H := (lin3zg_row.phase d r x i (core d r x i H)) (only parsing).
Notation row_mod d r x i H := (lin3zg_row.row_mod d r x i (core d r x i H)) (only parsing).
Notation layers d r x i H := (lin3zg_row.layers d r x i (core d r x i H)) (only parsing).
Section Fee.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : evenRow d r x i.
(* the slot at date t + 3 : the fee, the older word, and that the visit is paid *)
Local Notation P := (dP d).
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
Local Notation fee := (lin3e271_full.train_cost P (lin3e570_row.rowPrice d r (S t)) (lin3e570_row.rowPrice d r (S (S t)))).
Theorem fee_third : x=t+3 -> exists j gf,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some fee,Some gf) /\ lin3e776_enough.enoughSlot P fee /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3.
Proof.
 intro E1. pose proof H as (RA & Pl & _ & _ & X12 & _ & _ & _ & _ & Early). destruct (ready d r x i H (S x) ltac:(lia)) as (V & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof RA as (Rg & Ch & _).
 destruct (lin3w12_rowg.slot_any d r (lin3e565_tail.thirdLength x) 3 x RA D4 L2 (le_n _) E1 Early) as (Bg & _).
 rewrite (lin3e768_prior.phase_three d r x E1) in Bg|-*. cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & (_ & A5 & A6' & A7)).
 do 2 eexists. split;[reflexivity|]. split;[|exact (conj A5 A7)].
 exact (lin3e776_enough.fee_enough P _ _ Rg (proj1 (Early (S t) ltac:(lia))) (proj1 (Early (S (S t)) ltac:(lia)))).
Qed.
Theorem slot_fee : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ feeOK d g b /\ match b with None => 2 | Some _ => 0 end=x mod 4.
Proof.
 pose proof H as (RA & Pl & _ & _ & X12 & _ & _ & _ & Ev & Early). destruct ((ready d r x i H) (S x) ltac:(lia)) as (V & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof RA as (Rg & Ch & _).
 destruct (phase d r x i H) as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x RA D4 L2 S3 Es Early) as (Bg & Fb).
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
   { apply ((token_big d) _ Rg). apply (lin3i49_form.token_row d r j RA D4 L2). intros a Ha. apply Early. lia. }
   destruct (Early (lin3e565_seed.thirdDate j) ltac:(unfold lin3e565_seed.thirdDate in *;lia)) as (Q0 & _).
   do 3 eexists. split;[reflexivity|]. assert (Sf:lin3e767_fund.slotFee d r x=lin3e288_reserve.hold P (lin3e566_stream.rowGap d r j) (lin3e570_row.rowPrice d r (lin3e565_seed.thirdDate j))) by (rewrite <-Ej;reflexivity). rewrite Sf in A3,Rn|-*.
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
   split;[lia|]. split;[do 2 eexists;split;[reflexivity|exact (conj Eb Ec)]|]. split;[exact A4|]. split;[rewrite (lin3xv7_root.p4_scale P) in A3;(clear - A3;lia)|exact (conj A5 A7)].
Qed.
End Fee.
Section Walk.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation P := (dP d).
Hypothesis Big : 976<=P.
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Ok : lin3h97_row.rowOK d r (S x).
Hypothesis Jm : S x<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis Gd : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
(* marker 0 saved at the last date *)
Theorem saved_gen S0 f mg fr lo hi : readS P mg f S0 -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r x m) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) m (S0 T)).
Proof.
 intros Rd0 R0 R1 Lo Hi q s Q St.
 unfold rowGrow in *. unfold lin3e766_roll.afterPasses. pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv. assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia). destruct Rd0 as (gr & G1 & G0 & Rd).
 assert (Et:exists a,m-S x=S a /\ m-x=S (S a)) by (exists (m-S x-1);lia). destruct Et as (a & Et & Et'). rewrite Et,Et' in *.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 assert (Sb:savedCount d r x (x/2) (S (S a))=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 rewrite Sa in Sv|-*. rewrite Sb in *. rewrite !Nat.mul_succ_l in Hi|-*.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. destruct Tg as [Len Tg].
 set (c:=wideMarker d r (m-1)) in *. clearbody c.
 assert (Q64:64<=q) by (unfold Pnx in Lo;lia).
 destruct (gaps_G mg P (fr,3) _ q s R0 ltac:(clear - Big;lia) Tg Q64 ltac:(rewrite Len;(clear - Big Hi Jm Last Q Sv;lia)) ltac:(rewrite Len;destruct c;cbn;[exact I|destruct fr;cbn;auto]) St) as (e1 & E1 & M1).
 rewrite Len in M1. pose proof (trainM_ok _ _ _ E1) as Run1.
 assert (Fc:exists f2 a0,gapsG (fr,3) c=(f2,3) /\ f2<>lin3f27_link.FV /\ gapAdjG (fr,3) c=a0 /\ a0<=1).
 { destruct c as [|c];[exfalso;lia|]. destruct fr;cbn;do 2 eexists;(split;[reflexivity|split;[discriminate|split;[reflexivity|(clear;lia)]]]). }
 destruct Fc as (f2 & a0 & Fc & Nf & Ea & A1). rewrite Fc,Ea in M1.
 set (fb:=match f2 with lin3f27_link.F1=>true | _=>false end).
 assert (M0:funding mg fb P (q+c-a0) 3 e1) by (unfold fb,stateG in *;cbn [fst snd] in M1;destruct f2;[exact M1|exact M1|congruence]).
 destruct (lin3v13_scan.rewind_v d r (S x) Ok mg (S x) (x/2) (S a) ltac:(unfold rOK in R0;(clear - R0;lia)) (le_n _) Gd fb (q+c-a0) e1 ltac:(clear - A1 Jm Last Q64;lia)
   ltac:(rewrite Sa,Nat.mul_succ_l;(clear - Big Ea Hi Jm Last Q Q64;lia)) M0) as (o1 & l1 & e2 & y1 & Run2 & M2 & Sz & D1).
 rewrite Sa,Nat.mul_succ_l in Sz.
 assert (Ar:lin3xu3_core.frontX 1 mg P y1 e2).
 { unfold lin3xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S x) (x/2))%bool;cbn [lin3v13_scan.endF] in M2;[right|left];exact M2. }
 destruct (Rd y1 e2 ltac:(clear - A1 Big Jm Last Lo Q Sv Sz;lia) ltac:(clear - Ea Hi Jm Last Q Q64 Sz;lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3|]. split;[(clear - A1 Big G0 Jm Last Sv Sz;lia)|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers. rewrite D1,D2. reflexivity.
Qed.
End Walk.
Theorem even_walk d r x i m f S0 mg fr lo hi : evenRow d r x i -> S x<m -> 0<wideMarker d r (m-1) -> lin3f56_lean.clearOK d r (S x) -> readS (dP d) mg f S0 ->
 rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r x m+4<=limit (dP d) ->
 walkB mg (dP d) (fr,3) (f,3) lo hi (rowGrow d r x m) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) m (S0 T)).
Proof.
 intros H Jm Last Cl Rd. pose proof H as (R & Pl & _ & _ & X12 & _). pose proof (proj1 (proj1 R)) as Big. destruct (ready d r x i H (S x) ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 apply (saved_gen d r x m (proj1 (proj1 R)) Pl);[split;[lia|exact (conj Li (conj Hp (conj Hm He)))]|exact Jm|exact Last|exact (layers d r x i H m Jm Last)|exact Rd].
Qed.
Section Reads.
Variables (d:ldat) (r:Z) (x i f j q n:nat) (ls:list Z) (T v:Z) (back:nat->Z->N->list run->list run).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Hypothesis H : evenRow d r x i.
Hypothesis F : lin3xw3_fall.fallen P f j y ls q n T v.
Hypothesis Rz : x mod 4=2 \/ (150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P j y)<=3999*scale P)%Z.
Theorem fall_fee : exists js g b,lin3e729_caller.returnFields d r x=(js,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xw3_fall.feeRoom P n T g b /\ lin3xw3_fall.frontD b=evenFront x.
Proof.
 destruct (slot_fee d r x i H) as (js & g & b & Fl & Fe & (Gu & Ok) & Em). exists js,g,b. split;[exact Fl|]. split;[exact Fe|]. unfold evenFront. rewrite <-Em. split;[|destruct b;reflexivity].
 split;[exact Gu|]. destruct b as [gf|].
 - destruct Ok as ((b0 & c0 & -> & Eb & Ec) & _ & _ & Pb & Rb). split;[|exact (conj Pb Rb)]. apply (lin3xw3_fall.fall_zero P f j y ls q n T v F b0 c0 (proj1 H) Eb Ec). destruct Rz as [Z2|Z0];[exfalso;change (0=x mod 4) in Em;clear -Z2 Em;lia|exact Z0].
 - exact (lin3xw3_fall.fall_two P f j y ls q n T v F g (proj1 Ok) Gu (proj2 Ok)).
Qed.
Theorem fall_reads mg : rOK mg -> rOK (mg+1) -> (forall g R,back P y g R=trailRuns (lin3xu2_row.dropped (List.app ls [v]) (lin3e775_walk.shortToken q n T)) (lin3xu2_row.shortTape g R q n T)) ->
 readS P mg (evenFront x) (lin3xw4_visit.deepSlot back d y (lin3e729_caller.returnFields d r x)).
Proof.
 intros R0 R1 Bk. destruct fall_fee as (js & g & b & Fl & _ & Fr & Ff). exists (lin3xw3_fall.growD P b).
 split;[unfold lin3xw3_fall.growD;destruct b;lia|]. split;[unfold lin3xw3_fall.growD;destruct b;lia|]. intros q0 s Y Lim X. unfold lin3xw4_visit.deepSlot. rewrite Fl. cbv zeta.
 destruct (lin3xw3_fall.fall_slot P f j y ls q n T v F mg g b q0 s R0 R1 Fr Y Lim X) as (o & l & e & A & C & D). exists o,l,e. rewrite Ff in C. split;[exact A|]. split;[exact C|]. intro R. rewrite Bk. exact (D R).
Qed.
End Reads.
End lin3xw4_even.

Module lin3xw4_link.
(* The register walks a row whose date went deep, any row (d,r) with level coefficient lamT i, date x even, last date m, strip S n with n a variable.  No row name, no level.
   deepDate   : the numbers of the row: the price at the half marker is past the slot marker (landing) and on strip S n; later dates keep marker 0
   deepFront  : the exit front: F1 at x = 2 mod 4, FV at x = 0 mod 4, residue 3
   deep_walk  : arrival with any front of residue 3; margin one more; growth at most rowGrow, the same as for a paid date
   walkB is lin3xv4_link.walkB, so a deep row stands in a list of rows exactly as a leaned one. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition deepDate d r (x m i n:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x m /\ S x<m /\ 12<=x /\
 (dM d<y)%Z /\ (AP P<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ lin3xw4_visit.landing P y /\ lin3xu2_core.onStrip P (S n) y /\ 2<=dh d /\ dh d+S n<P /\ S n<=P/2 /\ lin3xu2_seed.windowed P (dh d) y) /\
 0<wideMarker d r (m-1) /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition deepFront (x:nat) : lin3f27_link.front := match x mod 4 with 2 => lin3f27_link.F1 | _ => lin3f27_link.FV end.
Section Deep.
Variables (d:ldat) (r:Z) (x m i n:nat).
Hypothesis H : deepDate d r x m i n.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma even : lin3xw4_even.evenRow d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & (Ev & _) & _ & Ea & _). pose proof (lin3xw4_even.ap_pos _ (proj1 A1)) as Ap. do 3 (split;[assumption|]). split;[intros _;exact (A4 ltac:(lia))|]. split;[exact A6|]. split;[exact A7|]. split;[lia|]. split;[exact A9|exact (conj Ev Ea)]. Qed.
Lemma band : (AP P<y<tollL P)%Z.
Proof. split;[exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))))|exact (lin3xw4_even.below d r x i even)]. Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof. pose proof H as (_ & _ & _ & _ & Jm & _ & _ & _ & _ & _ & Last & _). exact (lin3xw4_even.layers d r x i even m Jm Last). Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2). Proof. exact (lin3xw4_even.old_intact d r x i even). Qed.
Lemma high_slot : exists a b G,lin3xu2_core.highSlot P y a b G.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _ & H2 & J & _) & _). exact (lin3xw4_even.high_slot d r x i even ltac:(lia) Ld). Qed.
Lemma row_mod : (y mod 4=3)%Z. Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
Lemma fell : let '(ws,(q,n0,T,v)):=lin3xu2_core.cascadeH P n y in lin3xw3_fall.fallen P (P/2) (S n) y (lin3xu2_core.sixLabel P::ws) q n0 T v.
Proof. pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & _ & (_ & _ & On & H2 & J & J2 & W) & _). exact (lin3xw4_num.deep_fallen P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) row_mod H2 J J2 W high_slot On). Qed.
Lemma charge : x mod 4=2 \/ (150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P (S n) y)<=3999*lin3e774_residue.scale P)%Z.
Proof. right. pose proof H as (RA & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & On & _ & J & _) & _). pose proof (lin3e774_residue.scale_pos P). pose proof (proj2 (lin3xw4_num.strip_price P n y ltac:(lia) On)). lia. Qed.
Theorem slot_deep : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xw4_read.deepRead P n y g b /\ lin3xw4_read.frontD b=deepFront x.
Proof.
 pose proof fell as F. unfold lin3xw4_read.deepRead,lin3xw4_num.roomFor. destruct (lin3xu2_core.cascadeH P n y) as [ws [[[q n0] T] v]] eqn:E.
 exact (lin3xw4_even.fall_fee d r x i (P/2) (S n) q n0 (lin3xu2_core.sixLabel P::ws) T v even F charge).
Qed.
Theorem deep_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (deepFront x,3) lo hi (rowGrow d r x m) 1 (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.highBack P n) d r x m).
Proof.
 intros R0 R1. pose proof H as (_ & _ & _ & _ & Jm & _ & _ & _ & _ & _ & Last & _ & Cl). pose proof fell as F. destruct (lin3xu2_core.cascadeH P n y) as [ws [[[q n0] T] v]] eqn:E.
 refine (lin3xw4_even.even_walk d r x i m (deepFront x) _ mg fr lo hi even Jm Last Cl _ R0 R1).
 apply (lin3xw4_even.fall_reads d r x i (P/2) (S n) q n0 (lin3xu2_core.sixLabel P::ws) T v (fun P=>lin3xu2_row.highBack P n) even F charge mg R0 R1).
 intros g R. unfold lin3xu2_row.highBack. rewrite E. reflexivity.
Qed.
End Deep.
End lin3xw4_link.

Module lin3xw4_row.
(* A row whose price is past the slot marker, at row j of level k.
   strip_find : every price y >= 8 X + 11 P + 95 with 15 A <= 512 X - 40 * 4^(P - P/2) lies on a strip S n with S n <= P/2.
   landing_of : the landing at size P - 1 exists for such a price up to 9 X. *)
Import lin3e41_tow lin3e774_residue lin3xu2_core lin3xu2_seed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3xu0_row.rU lin3xu0_row.rM lin3xu0_row.rD lin3xu0_row.rR lin3e671_law.rootDate.
Lemma strip_up P x N : 15*(lin3e775_seed.lowStart P x+raise P 1)<8*scale P -> 8*scale P<=15*(lin3e775_seed.lowStart P x+raise P (S (S N))) ->
 exists n,(n<=N)%nat /\ onStrip P (S n) x.
Proof.
 intros Lo. induction N as [|N IH];intro Hi.
 - exists O. split;[lia|]. exact (conj Lo Hi).
 - destruct (Z_le_gt_dec (8*scale P) (15*(lin3e775_seed.lowStart P x+raise P (S (S N))))) as [A|A].
   + destruct (IH A) as (n & L & O). exists n. split;[lia|exact O].
   + exists (S N). split;[lia|]. split;[lia|exact Hi].
Qed.
(* The price is below the ladder's limit 512 by a relative distance of at least about 4^(-P/2). *)
Definition underLimit P (x:Z) : Prop := 15*chargeAt P x+40*scale (P-P/2)<=512*scale P.
(* the landing at size P - 1 exists from 8 X + 11 P + 95 on *)
Theorem landing_of P y : RegSz P -> 8*4^Z.of_nat P+11*Z.of_nat P+95<=y -> 100*y<=900*4^Z.of_nat P -> lin3xw4_visit.landing P y.
Proof.
 intros R Lo Hi. pose proof (proj1 R) as Big. pose proof (lin3h78_wide.toll_form _ R) as T. pose proof (lin3h78_wide.ap_form _ R) as A.
 pose proof (lin3w11_rows.size_pow _ Big) as Sp.
 pose proof (lin3e108_end.UKg_gen (P-1) ltac:(lia)) as U. rewrite lin3e108_end.UKg_C in U. change (lin3d25_window.UoN (P-1)+lin3s6_kd.KdC (P-1)) with (tollL (P-1)) in U.
 pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as B. pose proof (lin3xe3_num.kap_small (P-1)) as Kp. pose proof (lin3e35_hcr.pow4_L (P-1)) as L. replace (S (P-1)) with P in L by lia.
 split;[lia|]. split;lia.
Qed.
Theorem strip_find P y : RegSz P -> 8*4^Z.of_nat P+11*Z.of_nat P+95<=y -> underLimit P y -> exists n,(S n<=P/2)%nat /\ onStrip P (S n) y.
Proof.
 intros R Lo Hi. pose proof (proj1 R) as Big. assert (P2:(488<=P/2)%nat) by (apply Nat.div_le_lower_bound;lia). assert (P3:(P/2<P)%nat) by (apply Nat.div_lt;lia).
 destruct (strip_up P y (P/2-1)) as (n & N1 & O).
 - cbn [raise]. rewrite scaleS. unfold lin3e775_seed.lowStart,chargeAt. change (scale P) with (4^Z.of_nat P). lia.
 - pose proof (raise_closed (S (S (P/2-1))) P ltac:(lia)) as C. replace (S P-S (S (P/2-1)))%nat with (P-P/2)%nat in C by lia. rewrite scaleS in C.
   unfold underLimit in Hi. unfold lin3e775_seed.lowStart. lia.
 - exists n. split;[lia|exact O].
Qed.
Section Row.
Variables (k j:nat).
Hypothesis K : (6<=k)%nat.
Hypothesis J : (j+4<=k)%nat.
Local Notation d := (rD k j).
Local Notation P := (dP (rD k j)).
Lemma row_scale : (2<=dh d)%nat /\ (3*dh d+4<=P)%nat.
Proof. pose proof (proj1 (lin3xw4_res.row_seeded k j K J)) as B. split;[|exact B]. destruct j as [|[|z]];[change (2<=k+7)%nat|change (2<=k+9)%nat|change (2<=lin3e270_range.span k (lin3e584_row.rowIndex z))%nat;unfold lin3e270_range.span];lia. Qed.
End Row.
End lin3xw4_row.

Module lin3xw4b_link.
(* The register walks a row whose date fell as a whole train (15 A > 512 X, x <= 9 X, deepFall), any row (d,r), date x even, last date m.  The frame is that of lin3xw4_link (a deep row); only the slot's reading differs.
   trainDate  : the numbers of the row
   trainFront : the exit front: FV at x = 2 mod 4, F1 at x = 0 mod 4, residue 3
   train_link : walkB with the same lo, hi, growth as a deep or a leaned row, so it stands in a list of rows by walk_app *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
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
Lemma even : lin3xw4_even.evenRow d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & (Ev & _) & _ & Ea & _). pose proof (lin3xw4_even.ap_pos _ (proj1 A1)) as Ap. do 3 (split;[assumption|]). split;[intros _;exact (A4 ltac:(lia))|]. split;[exact A6|]. split;[exact A7|]. split;[lia|]. split;[exact A9|exact (conj Ev Ea)]. Qed.
Lemma band : (AP P<y<tollL P)%Z.
Proof. split;[exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))))|exact (lin3xw4_even.below d r x i even)]. Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof. pose proof H as (_ & _ & _ & _ & Jm & _ & _ & _ & _ & _ & Last & _). exact (lin3xw4_even.layers d r x i even m Jm Last). Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2). Proof. exact (lin3xw4_even.old_intact d r x i even). Qed.
Lemma high_slot : exists a b G,lin3xu2_core.highSlot P y a b G.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _ & H2 & J & _) & _). exact (lin3xw4_even.high_slot d r x i even ltac:(lia) Ld). Qed.
Lemma row_mod : (y mod 4=3)%Z. Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
Theorem slot_train : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xw4b_read.trainRead P g b /\ lin3xw4b_read.frontT b=trainFront x.
Proof.
 pose proof H as (((Rg & _) & _) & _). destruct (lin3xw4_even.slot_fee d r x i even) as (j & g & b & Fl & Fe & (Gu & Ok) & Em). exists j,g,b. split;[exact Fl|]. split;[exact Fe|]. split;[|unfold trainFront;rewrite <-Em;destruct b;reflexivity].
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf. pose proof (lin3e774_residue.scale_pos P) as X0. unfold lin3xw4b_read.trainRead,lin3xv7_read.markFit. destruct b as [gf|].
 - destruct Ok as (_ & R1 & Lo & Pb & Rb). split;[lia|exact (conj R1 (conj Pb Rb))].
 - destruct Ok as (Lo & R3). split;[nia|exact R3].
Qed.
Theorem train_link mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (trainFront x,3) lo hi (rowGrow d r x m) 1 (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.leanBack P (P/2-1)) d r x m).
Proof.
 intros R0 R1. pose proof H as (R & Pl & _ & _ & Jm & _ & _ & _ & _ & (_ & _ & Hi5 & H2 & J & X9 & Dp & W) & Last & _ & Cl). destruct slot_train as (js & g & b & Fld & _ & Dr & Ff). pose proof (proj1 band) as Yb. pose proof (lin3xw4_even.ap_pos _ (proj1 R)) as Ap.
 refine (lin3xw4_even.even_walk d r x i m (trainFront x) _ mg fr lo hi even Jm Last Cl _ R0 R1).
 exists (lin3xw4b_read.growT P b). split;[unfold lin3xw4b_read.growT;destruct b;lia|]. split;[unfold lin3xw4b_read.growT;destruct b;lia|]. intros q s Y Lim X. unfold lin3xw4_visit.deepSlot. rewrite Fld. cbv zeta. rewrite <-Ff.
 exact (lin3xw4b_read.train_slot P (dh d) y (proj1 R) (proj1 (proj2 R)) (proj1 (proj2 Pl)) H2 J W high_slot Hi5 (conj (Z.le_trans _ _ _ Ap (Z.lt_le_incl _ _ Yb)) X9) Dp mg g b q s R0 R1 Dr Y Lim X).
Qed.
End Train.
End lin3xw4b_link.

Module lin3xw4b_row.
(* The dates at which the register falls as a whole train, for row j of level k: even date, 512 X < 15 A, 100 x < 867 X, deepFall (trainPrice).
   rest_split : a price past the ladder's limit is a trainPrice, or lies in thinBelow (from 512 - 40/4^(P/2) to 512) or in thinAbove (deepFall fails). *)
Import lin3e41_tow lin3e774_residue lin3xu2_core lin3xu2_seed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation price := lin3xv6_kind.price.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lin3e570_row.rowPrice lin3xu0_row.rU lin3xu0_row.rM lin3xu0_row.rD lin3xu0_row.rR lin3e671_law.rootDate.
Section Row.
Variables (k j:nat).
Hypothesis K : (6<=k)%nat.
Hypothesis J : (j+4<=k)%nat.
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j))).
Definition trainPrice : Prop := 512*scale P<15*chargeAt P y /\ 100*y<867*X /\ lin3xv9_deep.deepFall P y.
(* The three cases for a price past the ladder's limit. *)
Definition thinBelow : Prop := ~lin3xw4_row.underLimit P y /\ 15*chargeAt P y<=512*scale P.
Definition thinAbove : Prop := 512*scale P<15*chargeAt P y /\ ~lin3xv9_deep.deepFall P y.
Theorem rest_split : ~lin3xw4_row.underLimit P y -> 100*y<867*X -> trainPrice \/ thinBelow \/ thinAbove.
Proof.
 intros U L. unfold trainPrice,thinBelow,thinAbove. destruct (Z_le_gt_dec (15*chargeAt P y) (512*scale P)) as [A|A];[right;left;tauto|].
 assert (Dc:lin3xv9_deep.deepFall P y \/ ~lin3xv9_deep.deepFall P y).
 { unfold lin3xv9_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P/2-1) y) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q)+6+scale (P/2)) 0) as [Y|Y];[left|right];exact Y. }
 destruct Dc as [D|D];[left;split;[lia|tauto]|right;right;split;[lia|exact D]].
Qed.
End Row.
End lin3xw4b_row.

Module lin3xx7_link.
(* A row at an even date with price at most AP on strip n, read by the next register: lowDate, slot_deep, low_walk_row (walkB, any front of residue 3 in, F1 or FV out, growth rowGrow).
   At a date 0 mod 4 the older word must fit behind the short one: lowered charge at most 26.66 X. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition lowDate d r (x m i n:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x m /\ S x<m /\ 12<=x /\
 (dM d<y)%Z /\ (0<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P n y /\ (x mod 4=2 \/ (150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P n y)<=3999*4^Z.of_nat P)%Z)) /\ 2<=dh d /\ dh d+n<P /\ n<=P/2 /\ lin3xu2_seed.windowed P (dh d) y) /\
 0<wideMarker d r (m-1) /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Local Notation deepFront := lin3xw4_link.deepFront.
Section Low.
Variables (d:ldat) (r:Z) (x m i n:nat).
Hypothesis H : lowDate d r x m i n.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma even : lin3xw4_even.evenRow d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & (Ev & _) & _ & Ea & _). do 3 (split;[assumption|]). split;[intros _;exact (A4 ltac:(lia))|]. split;[exact A6|]. split;[exact A7|]. split;[lia|]. split;[exact A9|exact (conj Ev Ea)]. Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof. pose proof H as (_ & _ & _ & _ & Jm & _ & _ & _ & _ & _ & Last & _). exact (lin3xw4_even.layers d r x i even m Jm Last). Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2). Proof. exact (lin3xw4_even.old_intact d r x i even). Qed.
Lemma low_slot : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _ & H2 & J & _) & _). exact (lin3xw4_even.low_slot d r x i even ltac:(lia) Ld). Qed.
Lemma row_mod : (y mod 4=3)%Z. Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
Lemma fell : let '(ws,(q,n0,T,v)):=lin3xu2_core.cascade P n y in lin3xw3_fall.fallen P (P/2) n y ws q n0 T v.
Proof. pose proof H as (RA & Pl & _ & _ & _ & _ & _ & A & _ & (_ & Ld & (On & _) & H2 & J & J2 & W) & _). exact (lin3xx7_read.low_fallen P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) row_mod H2 J J2 W (Z.lt_le_incl _ _ A) Ld low_slot On). Qed.
Lemma charge : x mod 4=2 \/ (150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P n y)<=3999*lin3e774_residue.scale P)%Z.
Proof. exact (proj2 (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))))))))). Qed.
Theorem slot_deep : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xx7_read.lowRead P n y g b /\ lin3xw4_read.frontD b=deepFront x.
Proof.
 pose proof fell as F. unfold lin3xx7_read.lowRead,lin3xx7_read.roomFor. destruct (lin3xu2_core.cascade P n y) as [ws [[[q n0] T] v]] eqn:E.
 exact (lin3xw4_even.fall_fee d r x i (P/2) n q n0 ws T v even F charge).
Qed.
Theorem low_walk_row mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (deepFront x,3) lo hi (rowGrow d r x m) 1 (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.cascadeBack P n) d r x m).
Proof.
 intros R0 R1. pose proof H as (_ & _ & _ & _ & Jm & _ & _ & _ & _ & _ & Last & _ & Cl). pose proof fell as F. destruct (lin3xu2_core.cascade P n y) as [ws [[[q n0] T] v]] eqn:E.
 refine (lin3xw4_even.even_walk d r x i m (deepFront x) _ mg fr lo hi even Jm Last Cl _ R0 R1).
 apply (lin3xw4_even.fall_reads d r x i (P/2) n q n0 ws T v (fun P=>lin3xu2_row.cascadeBack P n) even F charge mg R0 R1).
 intros g R. unfold lin3xu2_row.cascadeBack. rewrite E. reflexivity.
Qed.
End Low.
End lin3xx7_link.

Module lin3xy0_link.
(* A row walked one date past its deadline m with marker 0 gone there, in the frame walkB of the ordinary and the leaning rows.
   tall_gone : a paid row, no condition on the markers to spare.
   tall_gone_link : the same in the form linkAt (lists of ordinary rows).
   lean_gone : a leaning row (lin3xv4_link.leanDate at its own deadline).
   Any row; both entry fronts FE and F1 (FV excluded: the extra turn starts on KE). *)
(* the count of the extra turn *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e570_row lin3e714_train lin3e716_iter
 lin3e766_roll lin3e93_sweep lin3f27_link lin3f27_fold lin3f10_guard lin3i42_link lin3i03_meter lin3xv4_link.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker lin3e671_law.rootDate.
Local Transparent rearAfter savedCount.
Lemma saved_gone d r u h m a : u+S a=m -> wideMarker d r m=0 -> savedCount d r u h (S (S a))=0.
Proof. intros E W. cbn [savedCount]. rewrite E. exact W. Qed.
Theorem tall_gone_one d r u m a v mg fr lo hi : let P:=dP d in
 rOK mg -> rOK (mg+1) -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r u -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m -> u+S a=m ->
 lin3v13_scan.guardsV d r u (u/2) (S a) -> lin3e725_tag.pricesFit d r m (savedCount d r u (u/2) (S a)) -> 1<savedCount d r u (u/2) (S a) -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 botOKG P (FE,3) v -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+36)<=lo -> hi+rowGrow d r u (S m)+4<=limit P ->
 forall q s,lo<=q<=hi -> stateG mg P (fr,3) q s -> exists obj len e q',StepM s obj len e /\ stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\ q<=q'+2 /\ q'<=q+rowGrow d r u (S m) /\ q+(S m-u)*(P+3)<=q'+2 /\
  forall T,den (rowRuns d r u (S m) v T) 0inf=obj (den T 0inf).
Proof.
 cbv zeta. intros R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg Nf Lo Hi q s Q H.
 pose proof (lin3x92_cap.marker_gone d r m (proj1 Sp)) as W0. pose proof (saved_gone d r u (u/2) m a Em W0) as S0.
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 unfold rowGrow,rowRuns,afterPasses in *. replace (S m-u) with (S (S a)) in * by lia. rewrite S0 in *. 
 destruct (lin3xy0_read.gone_scan d r u (u/2) m a mg fr q s R0 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Nf ltac:(unfold Pnx in Lo;lia) ltac:(lia) H) as (o1 & l1 & e1 & y & Run1 & Ar & Ey & D1).
 assert (Bot:exists o l e q',StepM e1 o l e /\ stateG (mg+1) (Pnx (dP d)) (botG (FE,3) v) q' e /\ y<=q'+1 /\ q'<=y+3*dP d+9 /\ forall T,den (lin3e729_slots.slotRuns (dP d) v T) 0inf=o (den T 0inf)).
 { destruct Ar as [A|A].
   - exact (lin3i44_link.bottom_linkG mg (dP d) (FE,3) v y e1 R0 R1 ltac:(lia) Bg ltac:(lia) ltac:(lia) A).
   - exact (lin3v13_slot.bottom_linkV mg (dP d) v y e1 R0 R1 ltac:(lia) Bg ltac:(lia) ltac:(lia) A). }
 destruct Bot as (o & l & e & q' & Run & M & W1 & W2 & D). do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [trailRuns]. rewrite D1,D. reflexivity.
Qed.
Theorem tall_gone d r u m a v mg fr lo hi : let P:=dP d in
 rOK mg -> rOK (mg+1) -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r u -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m -> u+S a=m ->
 lin3v13_scan.guardsV d r u (u/2) (S a) -> lin3e725_tag.pricesFit d r m (savedCount d r u (u/2) (S a)) -> 1<savedCount d r u (u/2) (S a) -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 botOKG P (FE,3) v -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u (S m)+4<=limit P ->
 walkB mg P (fr,3) (botG (FE,3) v) lo hi (rowGrow d r u (S m)) 1 (rowRuns d r u (S m) v).
Proof.
 cbv zeta. intros R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg Nf Lo Hi q s Q H.
 destruct (tall_gone_one d r u m a v mg fr lo hi R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg Nf ltac:(lia) Hi q s ltac:(lia) H) as (o & l & e & q' & A & B & C & D & _ & F).
 exists o,l,e,q'. exact (conj A (conj B (conj C (conj D F)))).
Qed.
Theorem tall_gone_link d r u m a v mg fr f : let P:=dP d in
 rOK mg -> rOK (mg+1) -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r u -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m -> u+S a=m ->
 lin3v13_scan.guardsV d r u (u/2) (S a) -> lin3e725_tag.pricesFit d r m (savedCount d r u (u/2) (S a)) -> 1<savedCount d r u (u/2) (S a) -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 botOKG P (FE,3) v -> botG (FE,3) v=f -> fr<>FV -> lin3xt0_tall.linkAt mg (d,r,u,S m,v) (fr,3) f.
Proof.
 cbv zeta. intros R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg <- Nf fl lo hi ws Lo Hi Rest. refine (lin3xt0_tall.link_cons mg d r u (S m) v _ _ fl lo hi ws _ Rest). intros q s Q H.
 exact (tall_gone_one d r u m a v mg fr (lo+2*length ws) hi R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg Nf ltac:(lia) Hi q s Q H).
Qed.
Section Lean.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis H : leanDate d r x m i.
Hypothesis Sp : lin3exv_edge.spentMark d r m.
Hypothesis Two : 1<wideMarker d r (m-1).
Hypothesis Dg : lin3e716_turn.digitOK d r m.
Local Notation P := (dP d).
Theorem lean_gone mg fr lo hi : rOK mg -> rOK (mg+1) -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S m)+4<=limit P ->
 walkB mg P (fr,3) (leanFront x,3) lo hi (rowGrow d r x (S m)) 1 (lin3xv4_visit.leanRow d r x (S m)).
Proof.
 intros R0 R1 Nf Lo Hi q s Q St.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & _ & Hb & _ & Last & _ & Cl). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _).
 pose proof (proj1 (proj1 R)) as Big. pose proof (lin3zg_row.half_le x) as Hx. pose proof (slot_ok d r x m i H) as Sl. pose proof (layers d r x m i H) as Gd.
 pose proof (lin3zg_row.forms (dP d) (proj1 (lin3xv4_link.core d r x m i H))) as (_ & Ft & S1). assert (T0:(0<=tollL P)%Z) by (clear - Big Ft S1;lia).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 pose proof (lin3x92_cap.marker_gone d r m (proj1 Sp)) as W0.
 assert (Et:exists a,m-S x=S a) by (exists (m-S x-1);(clear - Jm;lia)). destruct Et as (a & Et). rewrite Et in Gd.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. rewrite <-Sa in Tg.
 unfold rowGrow,lin3xv4_visit.leanRow,afterPasses in *. replace (S m-S x) with (S (S a)) by lia. replace (S m-x) with (S (S (S a))) in * by (clear - Et Jm;lia).
 rewrite (saved_gone d r (S x) (x/2) m a ltac:(clear - Et Jm;lia) W0). rewrite (saved_gone d r x (x/2) m (S a) ltac:(clear - Et Jm;lia) W0) in *. rewrite (Nat.mul_succ_l (S (S a))) in Hi|-*.
 destruct (lin3xy0_read.gone_scan d r (S x) (x/2) m a mg fr q s R0 Big Pl Ok Cl Dg ltac:(clear - Et Jm;lia) Gd Tg ltac:(rewrite Sa;exact Two) T0 Sp Nf ltac:(unfold Pnx in Lo;(clear - Big Jm Lo Q;lia)) ltac:(clear - Big Ft Hi Jm Q;lia) St) as (o1 & l1 & e1 & y & Run1 & Ar & Ey & D1).
 destruct (drop_nums d r x m i H) as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rs & Ff).
 destruct (lin3xv4_read.read_lean P _ (rowPrice d r x) G Big (low_band d r x m i H) Hb N3 N4 Gg mg sa sb y e1 R0 R1 Rs ltac:(clear - Big Ey Jm Lo Q;lia) ltac:(clear - Ey Hi Jm Q;lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 assert (Gr:lin3xv4_read.growL P sa sb<=4*P+11) by (unfold lin3xv4_read.growL;destruct sa,sb;(clear - Big Jm X12;lia)).
 do 3 eexists. exists (y+lin3xv4_read.growL P sa sb).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[rewrite <-Ff;exact M3|]. split;[(clear - Big Ey Jm Sa Sv Two;lia)|]. split;[(clear - Ey Ft Gr Jm;lia)|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). etransitivity;[exact (D1 _)|]. rewrite D2. reflexivity.
Qed.
End Lean.
End lin3xy0_link.

Module lin3ya6_lean.
(* The pinch and fold parts with the rows a map of runs, so that a leaning row (price between AP and the toll) may stand anywhere.
   EntryBL, EntryAgainL : the arrival at the root with a map B of rows, without and with one more walk of row two. product_BL, product_againL : stop,
   walk, root law, arrival and rows (RowsL) give the level step.
   lean_again : row two leaning is walked once more by the occupied root at C = 3 mod 4 (lin3ya6_again.low_again, any price under the toll). entry_lean,
   entry_plainL : the arrival with row two leaning or ordinary (SecondLaw), over any rows that pass (PassL). *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3xu0_state lin3xv4_state.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation WalkG := lin3xt2_prod.WalkG.
Local Notation RowsL := lin3xv4_prod.RowsL.
Local Notation PassL := lin3xv4_entry.PassL.
Local Notation again := lin3ya6_three.again.
Local Notation gF := lin3xt2_prod.gF.
Local Notation atRootB := lin3xi2_seed.atRootB.
Local Notation RootLawB := lin3ya6_parts.RootLawB.
Local Notation RootLawAgain := lin3ya6_parts.RootLawAgain.
Local Opaque lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt lin3e671_law.rootDate lin3e566_law.thirdValue
 lin3e554_source.initialUpper.
Section Parts.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Definition steps : Prop := forall src:Q*tape,c0 -[tm]->+ src -> lin3v05_end.entW n0 z src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Definition EntryBL (B:list run->list run) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> lin3v05_end.entW n0 z src ->
 exists c X,src -[tm]->+ c /\ topOK n0 z X /\ atRootB n (B X) c.
Definition EntryAgainL (B B1:list run->list run) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> lin3v05_end.entW n0 z src ->
 exists c X,src -[tm]->+ c /\ topOK n0 z X /\ atRootB n (B X) c /\ again k (B X) (B1 X).
Theorem with_again B B1 : EntryBL B -> (forall X,again k (B X) (B1 X)) -> EntryAgainL B B1.
Proof. intros E A src Start Nx. destruct (E src Start Nx) as (c & X & R1 & Top & At). exists c,X. exact (conj R1 (conj Top (conj At (A X)))). Qed.
Theorem product_BL mm R B : k=z+7 -> StopOK n z mm -> WalkG n0 mm R -> RootLawB n0 R -> EntryBL B -> RowsL n0 z (gF R) B -> steps.
Proof.
 intros Kz St W L E Rw. refine (lin3xv4_prod.product_levelL n0 z mm R B Kz St W _ Rw).
 intros src Start Nx. destruct (E src Start Nx) as (c & X & R1 & Top & At). destruct (L _ c At) as (dst & R2 & Site).
 exists dst,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top Site)].
Qed.
Theorem product_againL mm R B B1 : k=z+7 -> StopOK n z mm -> WalkG n0 mm R -> RootLawAgain n0 R -> EntryAgainL B B1 -> RowsL n0 z (gF R) B1 -> steps.
Proof.
 intros Kz St W L E Rw. refine (lin3xv4_prod.product_levelL n0 z mm R B1 Kz St W _ Rw).
 intros src Start Nx. destruct (E src Start Nx) as (c & X & R1 & Top & At & Ag). destruct (L _ _ c Ag At) as (dst & R2 & Site).
 exists dst,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top Site)].
Qed.
Hypotheses (Kz:k=z+7) (Z1:0<=z).
Lemma l7 : 6<=k. Proof. clear - Kz. lia. Qed.
Theorem two_mapL B (src:Q*tape) : PassL n0 z B -> lin3v05_end.entW n0 z src -> exists mid X,src -[tm]->+ mid /\ topOK n0 z X /\ lin3e729_inner.beforeTwo n (B X) mid.
Proof. intros P. exact (lin3xv4_entry.two_map n0 z Kz Z1 (Z.le_refl _) B src P). Qed.
(* Row two leans *)
Theorem entry_lean B : LeanF k 0 -> PassL n0 z B -> EntryBL (fun X=>erowB k 0 false Lean (B X)).
Proof.
 intros Lf Ps src Start Nx. destruct (two_mapL B src Ps Nx) as (mid & X & R1 & Top & Bt). destruct (lin3xv4_two.lean_two n0 _ mid l7 Lf Bt) as (root & R2 & At).
 exists root,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top At)].
Qed.
Theorem lean_again T : LeanF k 0 -> again k (erowB k 0 false Lean T) (erowB k 0 true Lean T).
Proof.
 intro Lf. pose proof l7 as K. pose proof Lf as (_ & _ & _ & _ & _ & Last).
 pose proof (proj2 (lin3xv4_link.band _ _ _ _ _ (lean_date k 0 K ltac:(lia) (rM k 0) Lf (le_n _) Last))) as Ch.
 unfold again. cbv zeta. eexists. eexists. split;[exact (lin3ya6_again.low_again k C _ K (lin3e671_law.root_date k K) Ch)|reflexivity].
Qed.
(* Row two ordinary. *)
Theorem entry_plainL w2 B : lin3xs4_parts.SecondLaw n0 C w2 -> PassL n0 z B -> EntryBL (fun X=>rowsRuns [w2] (B X)).
Proof.
 intros (S2 & Sl) Ps src Start Nx. pose proof l7 as K. destruct (two_mapL B src Ps Nx) as (mid & X & R1 & Top & Bt).
 destruct (lin3e786_fields.to_root n _ mid K (proj1 (lin3e786_test.second_decides k K) S2) Bt) as (root & R2 & At).
 exists root,X. split;[exact (progress_trans _ _ _ _ R1 R2)|]. split;[exact Top|]. rewrite <-Sl. exact (lin3ya6_parts.root_bare n0 _ root At).
Qed.
Theorem plain_again w2 w3 T : C mod 4=3 -> 12<=C -> lin3xs4_parts.SecondLaw n0 C w2 -> lin3xs4_parts.SecondLaw n0 (S C) w3 -> again k (rowsRuns [w2] T) (rowsRuns [w3] T).
Proof. intros M L (_ & S2) (_ & S3). rewrite <-S2,<-S3. exact (lin3ya6_again.any_again k T l7 M L). Qed.

End Parts.
End lin3ya6_lean.

Module lin3ya6_lcover.
(* The rows when some lean.
   leans k j : the price at row j's date is between 8 and 10.66 tops, at an even date from 8.67 tops, and the date is at least two before the deadline.
   kindE : Lean if it leans, else the kind of lin3xv6_kind.
   row_missL : a missed row (price above AP and under the toll) that does not lean; missL_form gives its bands. Later files give such rows a law
   (lin3xz3_inst, lin3xz4_law) or a state (lin3xz1_rows).
   GoodE : what is asked of a row; fact_ofE : a row is GoodE or in a named case; rw_lean : the walk of a leaning row, its deadline raised or not. *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation FV := lin3f27_link.FV.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3xv4_link.walkB.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields
 lin3e653_start.horizonX lin3e653_start.horizonY.
Definition leanb (k j:nat) : bool := (Nat.ltb (S (rU k j)) (rM k j) && (8*top k j<=?price k j)%Z && (100*price k j<=?1066*top k j)%Z && (Nat.odd (rU k j) || (867*top k j<=?100*price k j)%Z))%bool.
Definition leans (k j:nat) : Prop := S (rU k j)<rM k j /\ (8*top k j<=price k j)%Z /\ (100*price k j<=1066*top k j)%Z /\ (rU k j mod 2=0 -> (867*top k j<=100*price k j)%Z).
Lemma leanb_iff k j : leanb k j=true <-> leans k j.
Proof.
 unfold leanb,leans. rewrite !Bool.andb_true_iff,Bool.orb_true_iff,Nat.ltb_lt,!Z.leb_le. split.
 - intros (((A & B) & D) & E). split;[exact A|split;[exact B|split;[exact D|]]]. intro Ev. destruct E as [O|E];[|exact E]. exfalso. apply Nat.odd_spec in O. destruct O as (a & Ea). pose proof (Nat.div_mod_eq (rU k j) 2). lia.
 - intros (A & B & D & E). split;[exact (conj (conj A B) D)|]. destruct (Nat.odd (rU k j)) eqn:O;[left;reflexivity|right]. apply E.
   rewrite <-Nat.negb_even in O. apply Bool.negb_false_iff in O. apply Nat.even_spec in O. destruct O as (a & Ea). symmetry. apply (Nat.mod_unique _ 2 a 0);lia.
Qed.
Lemma leans_dec k j : leans k j \/ ~leans k j.
Proof. destruct (leanb k j) eqn:E;[left;exact (proj1 (leanb_iff k j) E)|right;intro H;rewrite (proj2 (leanb_iff k j) H) in E;discriminate E]. Qed.
Definition kindE (k j:nat) : estate := if leanb k j then Lean else Reg (kindOf k j).
Lemma kindE_lean k j : leans k j -> kindE k j=Lean. Proof. intro H. unfold kindE. rewrite (proj2 (leanb_iff k j) H). reflexivity. Qed.
Lemma kindE_reg k j : ~leans k j -> kindE k j=Reg (kindOf k j). Proof. intro H. unfold kindE. destruct (leanb k j) eqn:E;[exfalso;exact (H (proj1 (leanb_iff k j) E))|reflexivity]. Qed.
Lemma toll_over k j : 6<=k -> j+4<=k -> (100*price k j<=1066*top k j)%Z -> (price k j<rowToll k j)%Z.
Proof.
 intros K J H. pose proof (proj1 (lin3xu0_row.row_reg k j K J)) as Rs. pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3xu0_row.row_wide k j K J) as W.
 pose proof (tops _ W) as T4. unfold rowToll,top in *. assert (B:(65536*(Z.of_nat (dP (rD k j))+2)<4^Z.of_nat (dP (rD k j)))%Z) by exact (lin3w11_rows.size_pow _ (proj1 Rs)). lia.
Qed.
Lemma paid_reg k j : 6<=k -> j+4<=k -> paid k j -> kindE k j=Reg Paid.
Proof. intros K J (N & T). rewrite kindE_reg;[rewrite (proj2 (kind_paid k j) (conj N T));reflexivity|]. intros (_ & _ & H & _). pose proof (toll_over k j K J H). lia. Qed.
Lemma tie_reg k j : rU k j=rM k j -> kindE k j=Reg Tie.
Proof. intro E. rewrite kindE_reg;[rewrite (proj2 (tie_kind k j) E);reflexivity|]. intros (H & _). lia. Qed.
(* The missed rows that do not lean. *)
Definition row_missL (k j:nat) : Prop := row_miss k j /\ ~leans k j.
(* The bands of such a row. *)
Theorem missL_form k j : row_missL k j -> (AP (dP (rD k j))<price k j<rowToll k j)%Z /\
 ((price k j<8*top k j)%Z \/ (1066*top k j<100*price k j)%Z \/ (rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z) \/ S (rU k j)=rM k j).
Proof.
 intros ((Lt & B) & N). split;[exact B|]. destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [E|E];[tauto|]. destruct (Z_lt_ge_dec (price k j) (8*top k j)) as [E1|E1];[tauto|].
 destruct (Z_lt_ge_dec (1066*top k j) (100*price k j)) as [E2|E2];[tauto|]. do 2 right. left.
 destruct (Nat.eq_dec (rU k j mod 2) 0) as [Ev|Od].
 - split;[exact Ev|]. destruct (Z_lt_ge_dec (100*price k j) (867*top k j)) as [E3|E3];[exact E3|]. exfalso. apply N. split;[lia|split;[lia|split;[lia|intros _;lia]]].
 - exfalso. apply N. split;[lia|split;[lia|split;[lia|intro Ev;exfalso;exact (Od Ev)]]].
Qed.
(* One row *)
Definition GoodE (k j:nat) : Prop := 13<=rU k j /\ (~leans k j -> Good k j) /\ eFact k j (kindE k j) /\ (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z.
Theorem fact_ofE k j : 6<=k -> j+4<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 row_low k j \/ row_missL k j \/ row_edge k j \/ row_high2 k j \/ row_high0 k j \/ GoodE k j.
Proof.
 intros K J Cb H. pose proof (zero_low k j K J Cb H) as Z0. destruct (leans_dec k j) as [L|L].
 - destruct (Nat.lt_ge_cases (rU k j) 13) as [G|G13];[left;exact G|]. pose proof L as (Jm & A & B & D).
   do 5 right. split;[exact G13|]. split;[intro N;contradiction|]. split;[|exact Z0]. rewrite (kindE_lean k j L). cbn [eFact]. unfold LeanF. cbv zeta.
   exact (conj Jm (conj (Nat.le_trans 12 13 _ ltac:(lia) G13) (conj A (conj B (conj D (saved_pos k j (rM k j-1) K J ltac:(lia) Z0)))))).
 - destruct (fact_of k j K J Cb H) as [G|[G|[G|[G|[G|(U13 & F)]]]]];[left;exact G|right;left;exact (conj G L)|do 2 right;left;exact G|do 3 right;left;exact G|do 4 right;left;exact G|].
   do 5 right. split;[exact U13|]. split;[intros _;exact (conj U13 (conj F Z0))|]. split;[rewrite (kindE_reg k j L);exact F|exact Z0].
Qed.
Lemma good_reg k j s : GoodE k j -> kindE k j=Reg s -> s=kindOf k j /\ Good k j.
Proof.
 intros (_ & B & _) E. destruct (leans_dec k j) as [L|L];[rewrite (kindE_lean k j L) in E;discriminate E|]. rewrite (kindE_reg k j L) in E. injection E as <-. exact (conj eq_refl (B L)).
Qed.
(* the walk of one row, its deadline raised (b) or not *)
Definition RW (k j:nat) (b:bool) (f:lin3f27_link.front) : Prop := forall lo hi,Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+erowG k j b (kindE k j)+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (enextS f (Z.of_nat (rU k j)) (kindE k j),3) lo hi (erowG k j b (kindE k j)) 1 (erowB k j b (kindE k j)).
Lemma rw_link k j b f s : kindE k j=Reg s -> lin3xt0_tall.linkAt (10+Z.of_nat j)%Z (rowV k j b s) (f,3) (nextS f (Z.of_nat (rU k j)) s,3) -> RW k j b f.
Proof.
 intros E L lo hi Lo Hi. rewrite E in Hi|-*. cbn [erowG erowB enextS] in Hi|-*. pose proof (rowV_size k j b s) as Sz.
 pose proof (lin3xv4_state.link_walk (10+Z.of_nat j)%Z (rowV k j b s) _ _ lo hi L) as W. cbv zeta in W. rewrite Sz in W. exact (W Lo Hi).
Qed.
Theorem rw_lean k j b f : 6<=k -> j+4<=k -> GoodE k j -> leans k j -> (b=true -> (valueAt (rD k j) (rR k j) (rM k j) 0<=AP (dP (rD k j)))%Z) -> RW k j b f.
Proof.
 intros K J (U13 & Bg & F & Z0) L Rs lo hi Lo Hi. rewrite (kindE_lean k j L) in F,Hi|-*. cbn [erowG erowB enextS eFact] in F,Hi|-*. rewrite <-(next_lean (rU k j) _ eq_refl).
 pose proof F as (Jm & _ & _ & _ & _ & Last).
 refine (lin3xv4_link.lean_walk (rD k j) (rR k j) (rU k j) (lim k j b) (S j) (lean_date k j K J (lim k j b) F ltac:(unfold lim;destruct b;lia) _) _ f lo hi (proj1 (rok j)) (proj2 (rok j)) Lo Hi).
 exact (lim_pos k j b K J ltac:(lia) Last Rs).
Qed.
Lemma rw_plain k j f : 6<=k -> j+4<=k -> GoodE k j -> RW k j false f.
Proof.
 intros K J G. destruct (leans_dec k j) as [L|L];[exact (rw_lean k j false f K J G L ltac:(discriminate))|].
 destruct (good_reg k j _ G (kindE_reg k j L)) as (_ & Gd). exact (rw_link k j false f _ (kindE_reg k j L) (link_of k j false f K J Gd ltac:(discriminate))).
Qed.
Lemma rw_paid k j f : 6<=k -> j+4<=k -> GoodE k j -> kindE k j=Reg Paid -> raisedOK k j -> ~gone_tall k j -> f<>FV -> RW k j true f.
Proof.
 intros K J G E Rs Ng Nf. destruct (good_reg k j _ G E) as (P & Gd). apply (rw_link k j true f _ E). rewrite P. exact (link_of k j true f K J Gd (fun _=>conj (eq_sym P) (conj Rs (conj Ng Nf)))).
Qed.
(* Any stretch *)

Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Lemma m2 : 1<=z -> 2<=z. Proof. exact (z2 n0 z Kz Rg). Qed.
Lemma m7 : 6<=k. Proof. clear - Kz. lia. Qed.
(* the arrival over rows three and up *)

Lemma ext_B B B1 : (forall X,B X=B1 X) -> EntryBL n0 z B -> EntryBL n0 z B1.
Proof. intros E H src Start Nx. destruct (H src Start Nx) as (c & X & R1 & Top & At). exists c,X. rewrite <-E. exact (conj R1 (conj Top At)). Qed.

End Cover.
End lin3ya6_lcover.

Module lin3xy0_row.
(* Row j of level k with its deadline raised by one, marker 0 saved or gone at the added date (lin3xu0_state.raisedOK). rw_tall : a paid row, with no
   condition on the markers to spare. rw_lean_any : a leaning row. Any row j; entry fronts FE and F1. *)
Import lin3b2_rle lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields
 lin3e653_start.horizonX lin3e653_start.horizonY.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Lemma two_before : 5<=m -> lin3exv_edge.spentMark d r m -> 1<wideMarker d r (m-1).
Proof.
 intros M5 (_ & _ & A0 & A1). destruct (lin3xi2_gone.ap_room k j d r K (lin3xu0_row.row_is k j K J)) as (Ar & Au).
 apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (m-1) 2 2);lia|lia|lia].
Qed.
Lemma digits_at : x<m -> (AP P<rowPrice d r x)%Z -> lin3e716_turn.digitOK d r m.
Proof.
 intros Lt A. destruct (lin3xu0_row.row_ready k j K J Lt) as (V & Li & _ & _ & _ & Mk).
 destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) A) as (Fo & _).
 exact (lin3e716_turn.digits_from d r (S j) x V Li Mk Fo m ltac:(lia)).
Qed.
Lemma toll_ap : (AP P<tollL P)%Z.
Proof.
 pose proof (proj1 (lin3xu0_row.row_reg k j K J)) as Rs. pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3h78_wide.ap_form _ Rs) as Af.
 pose proof (lin3w11_rows.size_pow _ (proj1 Rs)) as S0. lia.
Qed.
Lemma toll_pos : (0<=tollL P)%Z.
Proof.
 pose proof (proj1 (lin3xu0_row.row_reg k j K J)) as Rs. pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3w11_rows.size_pow _ (proj1 Rs)) as S0. lia.
Qed.
Theorem rw_tall f : GoodE k j -> kindE k j=Reg Paid -> raisedOK k j -> f<>FV -> RW k j true f.
Proof.
 intros G E Rs Nf. destruct Rs as [Sv|Sp].
 { apply (rw_paid k j f K J G E (or_introl Sv));[intros (N & _);lia|exact Nf]. }
 destruct (good_reg k j _ G E) as (Pk & (U13 & F & Z0)). rewrite <-Pk in F. destruct F as (Lt & Tl).
 pose proof (lin3xu0_row.row_reg k j K J) as Rg. pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 pose proof (lin3xu0_row.row_basic k j K J) as B. pose proof (lin3xu0_row.row_lam k j K J) as El. pose proof (lin3xu0_row.row_lined k j K J) as Lu.
 destruct (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) as (Cl & HA & HB & HC).
 pose proof (proj1 (proj1 Rg)) as Big. pose proof toll_ap as Ta.
 pose proof (lin3i17_zone.cut_gaps d r x m _ B ltac:(lia)) as Pf0. pose proof (lin3xu0_row.row_marked k j K J Lt) as Mk0.
 pose proof (lin3xt0_tall.tall_layers d r (S j) x m Pl El Rp Lu Mk0 Tl Pf0 ltac:(lia) Lt Z0) as Gd.
 pose proof (lin3xt0_tall.last_tall d r x m Pl ltac:(lia) Lt) as La. pose proof (lin3xt0_tall.saved_tall d r x m ltac:(lia) Lt) as St.
 assert (T1:1<wideMarker d r (m-1)) by (apply two_before;[clear -U13 Lt;lia|exact Sp]).
 assert (Et:exists a,m-x=S a) by (exists (m-x-1);lia). destruct Et as (a & Et). rewrite Et in Gd,La,St.
 destruct (slot_here k j ltac:(lia)) as (Sl & Es).
 destruct (lin3w12_rowg.slot_any d r _ _ x Rg (proj1 (proj2 Pl)) ltac:(rewrite El;apply lin3e40_w4.lamT_ge) Sl Es (fun a0 A=>lin3i12_fee.basic_early _ _ _ _ _ a0 B A)) as (Bk & Bf).
 destruct (rok j) as (R0 & R1). intros lo hi Lo Hi. rewrite E in Hi|-*. cbn [erowG erowB enextS nextS] in Hi|-*.
 unfold rowV,lim in Hi|-*. cbv zeta in Hi|-*. cbn [lin3f27_fold.rowsRuns lin3f27_fold.rowsGrow] in Hi|-*. rewrite Nat.add_0_r in Hi|-*. rewrite <-Bf.
 assert (P1:128<=P) by (clear -Big;lia).
 assert (Ok:lin3h97_row.rowOK d r x) by exact (conj P1 (conj Lu (conj HA (conj HB HC)))).
 assert (Ap:(AP P<rowPrice d r x)%Z) by (clear -Ta Tl;lia). assert (Em:x+S a=m) by (clear -Et Lt;lia).
 apply (lin3xy0_link.tall_gone d r x m a _ _ f lo hi R0 R1 Big Pl Ok Cl (digits_at Lt Ap) Em Gd La
  ltac:(rewrite St;exact T1) toll_pos Sp Bk Nf Lo Hi).
Qed.
Theorem rw_lean_any f : GoodE k j -> leans k j -> raisedOK k j -> f<>FV -> RW k j true f.
Proof.
 intros G L [Sv|Sp] Nf;[exact (rw_lean k j true f K J G L (fun _=>Sv))|].
 destruct G as (U13 & _ & F & Z0). intros lo hi Lo Hi. rewrite (kindE_lean k j L) in F,Hi|-*. cbn [erowG erowB enextS eFact] in F,Hi|-*. rewrite <-(next_lean (rU k j) _ eq_refl).
 pose proof F as (Jm & _ & _ & _ & _ & Last). pose proof (lean_date k j K J m F (le_n _) Last) as Ld. destruct (rok j) as (R0 & R1).
 pose proof (lin3xv4_link.band _ _ _ _ _ Ld) as (By & _).
 exact (lin3xy0_link.lean_gone d r x m (S j) Ld Sp (two_before ltac:(lia) Sp) (digits_at ltac:(lia) By) _ f lo hi R0 R1 Nf Lo Hi).
Qed.
End Row.
End lin3xy0_row.

Module lin3xx7_law.
(* Row laws as a state. A row at an unpaid date whose visit and reading are proved can stand in a list of rows, whatever its tape.
   LawF k j S f : row j of level k is unpaid at its date, and S (a map of runs) is what the visit leaves of the slot: the visit in any clock up to the
   deadline, and the walkB of the next register with front f out; the walk also with the deadline raised by one, marker 0 saved or gone there
   (lin3xu0_state.raisedOK).
   gone_gen : the walk one date past the deadline with marker 0 gone, for any slot that a register reads. *)
(* a slot that a register reads *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind
 lin3xv6_link.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FV := lin3f27_link.FV.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3xv4_link.walkB.
Local Notation StepM := lin3i03_meter.StepM.
Local Notation stateG := lin3i42_link.stateG.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation frontX := lin3xu3_core.frontX.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque tollL valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition slotRead P mg f (S0:list run->list run) : Prop := exists gr,gr<=4*P+13 /\ 1<=gr /\ forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> frontX 1 mg P y s ->
 exists o l e,StepM s o l e /\ stateG (mg+1) (Pnx P) (f,3) (y+gr) e /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Section Gone.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation P := (dP d).
Hypothesis Big : 976<=P.
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Rp : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis X12 : 12<=x.
Hypothesis Jm : S x<m.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Hypothesis Gd0 : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Hypothesis Sp : lin3exv_edge.spentMark d r m.
Hypothesis Two : 1<wideMarker d r (m-1).
Hypothesis Dg : lin3e716_turn.digitOK d r m.
Hypothesis T0 : (0<=tollL P)%Z.
Theorem gone_gen S0 f mg fr lo hi : slotRead P mg f S0 -> rOK mg -> rOK (mg+1) -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S m)+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r x (S m)) 1 (fun T=>afterPasses d r (S x) (x/2) (S m) (S0 T)).
Proof.
 intros (gr & G1 & G0 & Rd) R0 R1 Nf Lo Hi q s Q St.
 pose proof Gd0 as Gd. assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 pose proof (lin3x92_cap.marker_gone d r m (proj1 Sp)) as W0.
 assert (Et:exists a,m-S x=S a) by (exists (m-S x-1);lia). destruct Et as (a & Et). rewrite Et in Gd.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;lia).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. rewrite <-Sa in Tg.
 unfold lin3f27_link.rowGrow,lin3e766_roll.afterPasses in *. replace (S m-S x) with (S (S a)) by lia. replace (S m-x) with (S (S (S a))) in * by lia.
 rewrite (lin3xy0_link.saved_gone d r (S x) (x/2) m a ltac:(clear - Et Jm;lia) W0). rewrite (lin3xy0_link.saved_gone d r x (x/2) m (S a) ltac:(clear - Et Jm;lia) W0) in *. rewrite (Nat.mul_succ_l (S (S a))) in Hi|-*.
 destruct (lin3xy0_read.gone_scan d r (S x) (x/2) m a mg fr q s R0 Big Pl Ok Cl Dg ltac:(clear - Et Jm;lia) Gd Tg ltac:(rewrite Sa;exact Two) T0 Sp Nf ltac:(unfold Pnx in Lo;(clear - Big Jm Lo Q;lia)) ltac:(clear - Big Hi Jm Q;lia) St) as (o1 & l1 & e1 & y & Run1 & Ar & Ey & D1).
 destruct (Rd y e1 ltac:(clear - Big Ey Jm Lo Q;lia) ltac:(clear - Ey Hi Jm Q;lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 do 3 eexists. exists (y+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|]. split;[(clear - Ey G1 Jm;lia)|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). etransitivity;[exact (D1 _)|]. rewrite D2. reflexivity.
Qed.
End Gone.
(* The state *)
Definition lawRow k j (m:nat) (S0:list run->list run) (T:list run) : list run := afterPasses (rD k j) (rR k j) (S (rU k j)) (rU k j/2) m (S0 T).
Definition LawF k j (S0:list run->list run) (f:lin3f27_link.front) : Prop := let d:=rD k j in let r:=rR k j in let u:=rU k j in let P:=dP d in
 S u<rM k j /\ 13<=u /\ (rowPrice d r u<tollL P)%Z /\
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) (rM k j) A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] ->
   exists dst,c -[tm]->* dst /\ A (lawRow k j (rM k j) S0 R) (rM k j) [] dst) /\
 (forall b fr lo hi,(b=true -> raisedOK k j /\ fr<>FV) -> Z.to_nat (10+Z.of_nat j-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u (lim k j b)+4<=limit P ->
   walkB (10+Z.of_nat j)%Z P (fr,3) (f,3) lo hi (rowGrow d r u (lim k j b)) 1 (lawRow k j (lim k j b) S0)).
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis Ev : u mod 2=0.
Lemma digit_last : S u<m -> 13<=u -> lin3e716_turn.digitOK d r m.
Proof.
 intros Jm U13. destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (V & Li & _ & _ & _ & Mk).
 destruct (next_paid k j d r u K (lin3xu0_row.row_is k j K J) ltac:(lia) (past_ceiling k j K J ltac:(lia))) as (Pd & _).
 destruct (lin3e663_drift.reached_bar d r (S u) (S u/2) (le_n _) (Z.lt_le_trans _ _ _ (lin3xy0_row.toll_ap k j K J) Pd)) as (Fo & _).
 assert (Mk1:lin3e695_turn.markedFrom d r (S u)) by (intros a b A B;refine (Mk a b ltac:(lia) _);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.div_mod_eq (S u) 2);lia).
 exact (lin3e716_turn.digits_from d r (S j) (S u) V Li Mk1 Fo m ltac:(lia)).
Qed.
(* ---- price at most AP *)
Definition lowRoom : Prop := u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P (if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) y)<=3999*X)%Z.
End Row.
End lin3xx7_law.

Module lin3xx7_state.
(* Lists of rows in which a row may be a law. xstate = the states of lin3xv4_state (Old) or Law S f, a row whose visit and reading are proved
   (lin3xx7_law.LawF); S is the slot it leaves, f the front of the register behind it. xrowB (tape), xCarry, xFact : the functions of lin3xv4_state with
   the new case.
   two_law : row two at a law's date on the entry's way down; law_again : row two taken once more by the occupied root. *)
Import List lin3e221_loop lin3r_rules lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay lin3e642_call
 lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e650_root
 lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock
 lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner lin3e653_site lin3e617_path lin3e766_view lin3e766_roll.
Local Notation run := lin3b2_rle.run.
Local Notation estate := lin3xv4_state.estate.
Local Notation Reg := lin3xv4_state.Reg.
Local Notation Carry := lin3xu0_state.Carry.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow lin3e554_source.initialUpper.
Inductive xstate := Old (st:estate) | Law (Sl:list run->list run) (f:lin3f27_link.front).
Definition xCarry (st:xstate) : bool := match st with Old s => lin3xv4_state.eCarry s | Law _ _ => false end.
Lemma carry_is st : xCarry st=true -> st=Old (Reg Carry).
Proof. destruct st as [[s|]|Sl f];[destruct s| |];intro H;try discriminate H;reflexivity. Qed.
Definition xFact k j (st:xstate) : Prop := match st with Old s => lin3xv4_state.eFact k j s | Law Sl f => lin3xx7_law.LawF k j Sl f end.
Definition xrowB k j (b:bool) (st:xstate) (T:list run) : list run := match st with Old s => lin3xv4_state.erowB k j b s T | Law Sl f => lin3xx7_law.lawRow k j (lin3xu0_state.lim k j b) Sl T end.
Theorem two_law n0 Sl f R c : let n:=S n0 in let k:=level n in let C:=lin3e671_law.rootDate k in 7<=k -> lin3xx7_law.LawF k 0 Sl f -> lin3e729_inner.beforeTwo n R c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (lin3xx7_law.lawRow k 0 (lin3xu0_row.rM k 0) Sl R) dst.
Proof.
 intros n k C K Lf (z0 & Start & Row). pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F.
 pose proof (proj1 (lin3e668_law.final_bounds k C (PeanoNat.Nat.lt_le_incl _ _ K) F)) as J. pose proof (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as X.
 destruct (lin3e786_ready.second_ready k (lin3e653_start.horizonX k) (lin3e668_law.finalCall C) (PeanoNat.Nat.lt_le_incl _ _ K) X J) as [Stop Ready].
 pose proof Lf as (Jm & U13 & Tl & Vis & _).
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (lin3xu0_row.rU k 0) with x in Vis,Tl,Jm,U13. change (lin3xu0_row.rM k 0) with (S m) in *. change (lin3xu0_row.rD k 0) with (lin3e437_six.secondD k) in *. change (lin3xu0_row.rR k 0) with (lin3e554_source.initialUpper k) in *.
 assert (Begin:lin3e786_clock.endClock n C c R x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct (Vis (lin3e786_clock.endClock n C c) R z0 c (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking n C c (PeanoNat.Nat.lt_le_incl _ _ K) F) Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact (lin3e786_rear.low_rear k C _ (PeanoNat.Nat.lt_le_incl _ _ K) F Tl).
Qed.

Theorem law_again n0 Sl f T : let k:=level (S n0) in 7<=k -> lin3xx7_law.LawF k 0 Sl f -> lin3ya6_three.again k (xrowB k 0 false (Law Sl f) T) (xrowB k 0 true (Law Sl f) T).
Proof.
 intros k K (_ & _ & Tl & _). unfold lin3ya6_three.again. cbv zeta. eexists. eexists. split;[exact (lin3ya6_again.low_again k (lin3e671_law.rootDate k) _ (PeanoNat.Nat.lt_le_incl _ _ K) (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) Tl)|reflexivity].
Qed.
End lin3xx7_state.

Module lin3xy4_walk.
(* The walk of an unpaid row over any slot that a register reads (lin3xx7_law.slotRead), marker 0 saved at the last date.  Marker 0 gone: lin3xx7_law.gone_gen. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Section Walk.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation P := (dP d).
Hypothesis Big : 976<=P.
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Ok : lin3h97_row.rowOK d r (S x).
Hypothesis Jm : S x<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis Gd : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
(* marker 0 saved at the last date *)
Theorem saved_gen S0 f mg fr lo hi : lin3xx7_law.slotRead P mg f S0 -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x m+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r x m) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) m (S0 T)).
Proof. exact (lin3xw4_even.saved_gen d r x m Big Pl Ok Jm Last Gd S0 f mg fr lo hi). Qed.
End Walk.
End lin3xy4_walk.

Module lin3ya4_high0.
(* A row at a date 0 mod 4 with price at most AP on strip n, with no bound on the lowered charge (cellDate).
   layers : the guards of its later visits; slot_cell : its fee is the train cost of the two prices before the date, and the older word stands behind it. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition cellDate d r (x m i n:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x m /\ S x<m /\ 12<=x /\
 (dM d<y)%Z /\ (0<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P n y /\ x mod 4=0) /\ 2<=dh d /\ dh d+n<P /\ n<=P/2 /\ lin3xu2_seed.windowed P (dh d) y) /\
 0<wideMarker d r (m-1) /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Section Low.
Variables (d:ldat) (r:Z) (x m i n:nat).
Hypothesis H : cellDate d r x m i n.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma even : lin3xw4_even.evenRow d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & (Ev & _) & _ & Ea & _). do 3 (split;[assumption|]). split;[intros _;exact (A4 ltac:(lia))|]. split;[exact A6|]. split;[exact A7|]. split;[lia|]. split;[exact A9|exact (conj Ev Ea)]. Qed.
Lemma pos_price : (0<=y)%Z.
Proof. pose proof even as (_ & _ & _ & _ & _ & _ & A & _). exact A. Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof. pose proof H as (_ & _ & _ & _ & Jm & _ & _ & _ & _ & _ & Last & _). exact (lin3xw4_even.layers d r x i even m Jm Last). Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2). Proof. exact (lin3xw4_even.old_intact d r x i even). Qed.
Lemma low_slot : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _ & H2 & J & _) & _). exact (lin3xw4_even.low_slot d r x i even ltac:(lia) Ld). Qed.
Lemma row_mod : (y mod 4=3)%Z. Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
Theorem slot_cell : exists j gf,let b:=lin3e570_row.rowPrice d r (x-2) in let c:=lin3e570_row.rowPrice d r (x-1) in let g:=lin3e271_full.train_cost P b c in
 lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,Some gf) /\ lin3e776_enough.enoughSlot P g /\ lin3e722_price.earlyPrice P b /\ lin3e722_price.earlyPrice P c /\ (Z.of_N g<=64*p4 (Pnx P))%Z /\
 lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3.
Proof.
 pose proof low_slot as Sl. pose proof row_mod as X3. pose proof pos_price as Yp.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _ & _ & _ & (Ev & Ld & (On & Rz) & H2 & J & J2 & W) & _ & Early & _). destruct (Rd ltac:(lia)) as (V & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof RA as (Rg & Ch & _).
 destruct (lin3xw4_even.phase d r x i even) as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x RA D4 L2 S3 Es Early) as (Bg & Fb).
 assert (Sq:(exists A,A=lin3e774_residue.scale P /\ 1000000<=A)%Z) by (eexists;split;[reflexivity|exact (lin3e38_sz.A_big P Rg)]). destruct Sq as (A & EA & A6).
 assert (Pn:(p4 (Pnx P)=65536*((A*A)*(A*A)))%Z) by (rewrite EA;apply lin3xu3_num.pnx_big).
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - exfalso. clear -Rz Em. change ((1+1) mod 4) with 2 in Em. lia.
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   assert (Ej:lin3e565_tail.thirdLength x=j) by (apply (lin3w01_ties.len_of x j 3);[lia|unfold lin3e565_seed.thirdDate in Es;lia]).
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6' & A7)).
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   assert (Ec:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (S (lin3e565_seed.thirdDate j))))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   rewrite Ej in *. assert (X2:x-2=S (lin3e565_seed.thirdDate j)) by (clear -Es;lia). assert (X1:x-1=S (S (lin3e565_seed.thirdDate j))) by (clear -Es;lia). rewrite X2,X1. pose proof (p4_nonneg (Pnx P)) as N0.
   do 2 eexists. cbv zeta. split;[reflexivity|]. split;[exact (lin3e776_enough.fee_enough P _ _ Rg (proj1 Eb) (proj1 Ec))|]. split;[exact Eb|]. split;[exact Ec|].
   split;[|exact (conj A5 A7)]. assert (Q:(Z.of_N (lin3e570_slots.feeAt d r (lin3e565_seed.thirdDate j))<=64*p4 (Pnx P))%Z) by lia. exact Q.
Qed.
End Low.
End lin3ya4_high0.
