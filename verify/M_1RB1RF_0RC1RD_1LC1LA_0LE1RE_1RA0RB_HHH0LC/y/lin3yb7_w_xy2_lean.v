(* lin3yb7_w_xy2_lean, by hand (stage lin3xy2): ONE LEANING ROW OF THE LINE, from the row's rectangle (section hypotheses as lin3yb7_w_xy1_cone.One).
   lean_kind  : price above AP up to 10.66 X, odd date, or even date from 8.67 X on.  strip_kind : even date, 8 X + 11 P + 95 up to the strip limit.  train_kind : even date above it, deep fall.
   Each gives the row end (register), one visit more, the walk at the deadline D0, and the walk at S D0 (the row below carries, or row two under the low root).
   No bound on the date but Big (from the row's size), no level, no step bound. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb1_date lin3yb1_four lin3yb1_kind.
From L3 Require lin3xv4_visit lin3xv4_link lin3xw4_visit lin3xw4_link lin3xw4_row lin3xw4_res lin3xw4b_link lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3xy0_link lin3ya8_z_xv4_link lin3e776_enough.
From L3 Require lin3e766_growth lin3e766_turn lin3e732_parent lin3e729_caller lin3e729_row lin3e665_align lin3e305_room lin3i43_root lin3i43_lean lin3i43_rows lin3i37_row lin3e735_plain lin3e725_tag lin3e722_price lin3e716_iter lin3e716_turn lin3exv_edge lin3h78_wide lin3xe3_num lin3e653_find.
From L3 Require lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3ex6u_y01h_orbit lin3xs6_z_f10_guard lin3e659_bound lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_turn lin3e318_three lin3e27_geo lin3e38_lvl lin3e38_sz lin3e42_fast lin3e39_inst lin3e227_upper lin3e9_unit lin3x17_row lin3f27_link lin3f56_lean lin3e714_train lin3e664_prefix lin3e664_solid lin3e565_seed lin3e565_tail lin3e772_index lin3e774_residue.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
(* two markers are left below AP the visit before marker 0 goes *)
Lemma two_marks d r m : 5<=m -> (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d r m -> 1<wideMarker d r (m-1).
Proof.
 intros M5 Au (_ & _ & A & B). unfold lin3e659_bound.wideMarker.
 destruct (lin3e653_find.boundary_spec (fun i=>(valueAt d r (m-1) i<=?AP (dP d))%Z) ((m-1)/2)) as (_ & G & _).
 assert (H2:2<=(m-1)/2) by (apply (Nat.div_le_lower_bound (m-1) 2 2);lia). cbv beta in G.
 set (w:=lin3e653_find.boundary_at (fun i=>(valueAt d r (m-1) i<=?AP (dP d))%Z) ((m-1)/2)) in *.
 destruct (le_lt_dec w 1) as [L|L];[exfalso|exact L]. destruct G as [G|G];[lia|]. destruct w as [|[|w]];[| |lia];apply Z.leb_gt in G;lia.
Qed.
(* the train's price window, any size and price (lin3xw4b_row.trainPrice) *)
Definition trainAt (P:nat) (y:Z) : Prop := (512*lin3e774_residue.scale P<15*lin3e772_index.chargeAt P y)%Z /\ (100*y<867*4^Z.of_nat P)%Z /\ lin3xv9_deep.deepFall P y.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma u13 : 13<=u. Proof. exact (proj1 Big). Qed.
Lemma P4 : dP d mod 4=0. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs : forall v,((dlam d*v+dkap d) mod 4=3)%Z. Proof. intro v. rewrite El,Ek. exact (lin3e735_plain.tier_residue ka (S i) K7 v). Qed.
Lemma Vi : lin3e664_prefix.viable d r. Proof. exact (lin3ex6u_c_i37_row.rect_viable _ _ _ _ _ R). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj Vi (conj P4 Rs)). Qed.
Lemma RA : lin3e42_fast.RegA P. Proof. exact (proj1 (proj2 R)). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r u.
Proof. exact (lin3i37_row.marked_age d r u (S i) (proj1 Vi) Co El (lin3yb7_ready.date_age ka d (S i) u Dh Big)). Qed.
Lemma Du : lin3e665_align.durable d r u. Proof. exact (lin3i37_row.durable_marked d r u (proj1 Vi) (proj1 Li) Mk). Qed.
Lemma rdy m : lin3e729_row.readyRow d r (S i) u m.
Proof. intros _. exact (conj Vi (conj El (conj Ra (conj Du (conj Li Mk))))). Qed.
Lemma early a : 1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a).
Proof.
 intro A. assert (E:a<=8+4*h+q) by (unfold thirdDate in A;clear - A;lia).
 exact (lin3ex6u_c_i41_prices.rect_early d W xs _ _ R Rs P4 a (proj1 A) E (Nat.Div0.div_le_mono _ _ 2 E)).
Qed.
Lemma Cl : lin3f56_lean.clearOK d r (S u).
Proof. refine (proj1 (lin3yb7_ready.date_lean d r ka (S i) (S u) K7 _ Ep El Ek Pl Ra (lin3yb7_ready.date_up ka (S i) u (S u) (le_S _ _ (le_n _)) Big))). clear - I. lia. Qed.
Lemma Kp0 : (0<=dkap d)%Z. Proof. rewrite Ek. exact (lin3e305_room.kap_all ka (S i) ltac:(clear - K;lia)). Qed.
Lemma sizes : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P /\ (976<=P)%nat)%Z.
Proof.
 pose proof (proj1 RA) as Rz. pose proof (proj1 Rz) as B. split;[exact (lin3h78_wide.ap_form _ Rz)|]. split;[exact (lin3w11_rows.size_pow _ B)|]. clear - B. unfold lin3e38_sz.RegSz in *. lia.
Qed.
Lemma mark_pos m : 5<=m -> (valueAt d r (m-1) 0<=AP P)%Z -> 0<wideMarker d r (m-1).
Proof. intros M H. exact (lin3i43_root.pos_wide d r (m-1) ltac:(clear - M;lia) H). Qed.
(* the price of a leaning row *)
Hypothesis Ab : (AP P<y)%Z.
Hypothesis Tp : (100*y<=1066*4^Z.of_nat P)%Z.
Lemma money : (dM d<y)%Z. Proof. pose proof sizes as (A & B & _). pose proof Mny as C. pose proof Ab as D. clear - A B C D. lia. Qed.
Lemma low_toll : (AP P<y<tollL P)%Z.
Proof. split;[exact Ab|]. pose proof (lin3h78_wide.toll_form _ (proj1 RA)) as T. pose proof sizes as (A & B & _). pose proof Tp as C. clear - A B C T. lia. Qed.
Lemma keep_u o : keepM d r u pm (Some o).
Proof.
 split;[exact Upm|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|]. exact (lin3e766_growth.restart_visits d r (S i) u Vi El Ra Du Mk money).
Qed.
Lemma ends o : turnsTo d r u o -> forall v,endM d r h u pm v (Some o).
Proof. intros T v. exact (turn_end d r h q pm v o Q (lin3yb7_w_xy1_one.fund_rect d r W xs h q _ R (lin3yb7_w_xy1_orbit.half2 _ _) eq_refl Q) (keep_u o) T). Qed.
Lemma rok1 mg : (1<=mg)%Z -> lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1). Proof. unfold lin3xs6_z_f10_guard.rOK. clear. lia. Qed.
Lemma floor_low mg lo : Z.to_nat (mg+1-536870912)+(Pnx P+39)<=lo -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo. Proof. clear. lia. Qed.
(* WHAT A LEANING ROW GIVES: far = the walk one visit past the deadline is available *)
Definition leanGives (o:list run->list run) (fo:lin3f27_link.front) (far:Prop) : Prop := forall v,
 endM d r h u pm v (Some o) /\ keepM d r u pm (Some o) /\ linkM false d r u D0 D0 v (Some o) (fun _=>fo) /\ (far -> linkM true d r u D0 (S D0) v (Some o) (fun _=>fo)).
(* 0. THE STRIP LAW AND THE TRAIN LAW (lin3xw4, lin3xw4b): even dates below 8.67 X; the deck shares width and residue with the pinch deck rD ka i *)
Definition stripRear (e:nat) : list run->list run := fun T=>lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.highBack P0 e) d y (returnFields d r u) T.
Definition trainRear : list run->list run := fun T=>lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.leanBack P0 (P0/2-1)) d y (returnFields d r u) T.
Section Even.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Ev : u mod 2=0.
Lemma wind : lin3xu2_seed.windowed P (dh d) y.
Proof.
 pose proof (Mk u (u/2) (le_n _) (le_n _)) as X. change (valueAt d r u (u/2)) with y in X. rewrite Fh,Fc in X.
 pose proof (lin3xw4_res.row_windowed ka i y K7 I X) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i K7 I),<-Ep in H. exact H.
Qed.
Lemma scales : 2<=dh d /\ 3*dh d+4<=P.
Proof. pose proof (lin3xw4_row.row_scale ka i K7 I) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i K7 I),<-Ep in H. exact H. Qed.
Lemma halfP : 1<=P/2 /\ 2*(P/2)<=P /\ P<=2*(P/2)+1.
Proof.
 pose proof (proj1 (proj1 RA)) as B. split;[apply Nat.div_le_lower_bound;[discriminate|clear - B;lia]|]. pose proof (Nat.div_mod_eq P 2) as A. pose proof (Nat.mod_upper_bound P 2 ltac:(discriminate)) as C. clear - A C. lia.
Qed.
Theorem strip_kind : (8*4^Z.of_nat P+11*Z.of_nat P+95<=y)%Z -> lin3xw4_row.underLimit P y -> exists e,leanGives (stripRear e) (lin3xw4_link.deepFront u) (valueAt d r D0 0<=AP P)%Z.
Proof.
 intros Lo Hi. pose proof (proj1 RA) as Rz. destruct (lin3xw4_row.strip_find P y Rz Lo Hi) as (e & N2 & On). exists e. destruct scales as (H2 & H3). destruct halfP as (_ & H4 & H5). pose proof u13 as U13.
 assert (N1:dh d+S e<P) by (clear - H3 H4 N2;lia).
 assert (Dt:forall m,S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xw4_link.deepDate d r u m (S i) e).
 { intros m Hm Z0. unfold lin3xw4_link.deepDate. cbv zeta.
   split;[exact RA|]. split;[exact Pl|]. split;[exact Kp0|]. split;[exact (rdy m)|]. split;[exact Hm|]. split;[clear - U13;lia|]. split;[exact money|]. split;[exact Ab|]. split;[exact Tp|]. split.
   - split;[exact Ev|]. split;[|split;[exact On|split;[exact H2|split;[exact N1|split;[exact N2|exact wind]]]]].
     apply lin3xw4_row.landing_of;[exact Rz|exact Lo|]. pose proof sizes as (_ & Sp & _). unfold lin3xw4_row.underLimit,lin3e772_index.chargeAt in Hi.
     assert (S0:(0<lin3e774_residue.scale (P-P/2))%Z) by (unfold lin3e774_residue.scale;apply Z.pow_pos_nonneg;clear;lia). change (lin3e774_residue.scale P) with (4^Z.of_nat P)%Z in Hi. clear - Hi S0 Sp. lia.
   - split;[exact (mark_pos m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact early|exact Cl]. }
 assert (Lt:S u<D0) by (pose proof Pm as X;pose proof Upm as Y;clear - X Y;lia). pose proof (Dt D0 Lt Zero) as H.
 assert (Tn:turnsTo d r u (stripRear e)).
 { intros T z j G a b _ EF. unfold stripRear. pose proof (lin3xw4_link.old_intact d r u D0 (S i) e H) as Old.
   destruct (lin3xw4_link.slot_deep d r u D0 (S i) e H) as (js & g & b' & F & Fee & _). pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _) & _).
   rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
   refine (lin3xw4_visit.deep_turn d r u Vi Ra ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Ld (fun P0=>lin3xu2_row.highBack P0 e) js g b' T _ Fee).
   exact (lin3xw4_visit.strip_walk d r u Vi Ra Du Li Mk Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Ld H2 e N1 wind On). }
 intro v. split;[exact (ends _ Tn v)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (rok1 mg Mg) as (R0 & R1). exact (lin3xw4_link.deep_walk d r u D0 (S i) e H mg fr lo hi R0 R1 (floor_low mg lo L1) L2).
 - intros Z1 mg fr lo hi Mg _ _ L1 L2. destruct (rok1 mg Mg) as (R0 & R1).
   refine (lin3xw4_link.deep_walk d r u (S D0) (S i) e (Dt (S D0) ltac:(clear - Lt;lia) _) mg fr lo hi R0 R1 (floor_low mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
Qed.
Theorem train_kind : trainAt P y -> leanGives trainRear (lin3xw4b_link.trainFront u) (valueAt d r D0 0<=AP P)%Z.
Proof.
 intros (Hi & Lo & Dp). pose proof (proj1 RA) as Rz. destruct scales as (H2 & H3). destruct halfP as (H1 & H4 & H5). pose proof u13 as U13. pose proof sizes as (Apf & Sp & _).
 assert (Hy:(512*4^Z.of_nat P<15*(12*Z.of_nat P+16+4*y))%Z) by exact Hi.
 assert (Dt:forall m,S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xw4b_link.trainDate d r u m (S i)).
 { intros m Hm Z0. unfold lin3xw4b_link.trainDate. cbv zeta.
   split;[exact RA|]. split;[exact Pl|]. split;[exact Kp0|]. split;[exact (rdy m)|]. split;[exact Hm|]. split;[clear - U13;lia|]. split;[exact money|]. split;[exact Ab|]. split;[exact Tp|]. split.
   - split;[exact Ev|]. split;[apply lin3xw4_row.landing_of;[exact Rz|clear - Hy Sp;lia|clear - Lo;lia]|].
     split;[exact Hi|]. split;[exact H2|]. split;[clear - H3 H4;lia|]. split;[clear - Lo;lia|]. split;[exact Dp|exact wind].
   - split;[exact (mark_pos m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact early|exact Cl]. }
 assert (Lt:S u<D0) by (pose proof Pm as X;pose proof Upm as Y;clear - X Y;lia). pose proof (Dt D0 Lt Zero) as H.
 assert (Tn:turnsTo d r u trainRear).
 { intros T z j G a b _ EF. unfold trainRear. pose proof (lin3xw4b_link.old_intact d r u D0 (S i) H) as Old.
   destruct (lin3xw4b_link.slot_train d r u D0 (S i) H) as (js & g & b' & F & Fee & _). pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & _) & _).
   destruct (lin3xw4b_link.high_slot d r u D0 (S i) H) as (a1 & b1 & G1 & Sl).
   pose proof (lin3xv9_deep.deep_numbers P (dh d) y a1 b1 G1 (proj1 RA) P4 H2 ltac:(clear - H3 H4;lia) (lin3xu9_cast.fam_windowed P (dh d) y wind) Sl Hi ltac:(change (lin3e774_residue.scale P) with (4^Z.of_nat P)%Z;clear - Apf Sp Lo Ab;lia) Dp) as Nm.
   rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
   refine (lin3xw4_visit.deep_turn d r u Vi Ra ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Ld (fun P0=>lin3xu2_row.leanBack P0 (P0/2-1)) js g b' T _ Fee).
   refine (lin3xw4_visit.train_walk d r u Vi Ra Du Li Mk Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Ld H2 (P/2-1) ltac:(clear - H1 H3 H4;lia) wind Hi _).
   change (valueAt d r u (u/2)) with y. destruct (lin3xu2_core.cascadeH P (P/2-1) y) as [ws [[[q0 e] T0] v0]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))). }
 intro v. split;[exact (ends _ Tn v)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (rok1 mg Mg) as (R0 & R1). exact (lin3xw4b_link.train_link d r u D0 (S i) H mg fr lo hi R0 R1 (floor_low mg lo L1) L2).
 - intros Z1 mg fr lo hi Mg _ _ L1 L2. destruct (rok1 mg Mg) as (R0 & R1).
   refine (lin3xw4b_link.train_link d r u (S D0) (S i) (Dt (S D0) ltac:(clear - Lt;lia) _) mg fr lo hi R0 R1 (floor_low mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
Qed.
End Even.
(* 1. THE LEAN LAW (lin3xv4) *)
Definition leanRear : list run->list run := fun T=>lin3xv4_visit.leanSlot d y (returnFields d r u) T.
Hypothesis Even1 : u mod 2=0 -> (867*4^Z.of_nat P<=100*y)%Z.
Lemma lean_date m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xv4_link.leanDate d r u m (S i).
Proof.
 intros Hm Z0. unfold lin3xv4_link.leanDate. cbv zeta. pose proof u13 as U13.
 split;[exact RA|]. split;[exact Pl|]. split;[exact Kp0|]. split;[exact (rdy m)|]. split;[exact Hm|]. split;[clear - U13;lia|].
 split;[exact money|]. split;[exact Ab|]. split;[exact Tp|]. split;[exact Even1|]. split;[exact (mark_pos m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact early|exact Cl].
Qed.
Lemma lean_turns : turnsTo d r u leanRear.
Proof.
 intros T z j G a b Rt EF. unfold leanRear. rewrite EF. pose proof Rt as (Pres & View & Tail). rewrite EF in View.
 pose proof (lin3e732_parent.clock_keep d r u z T Pres) as Old. pose proof u13 as U13.
 assert (Room:lin3xv4_visit.lean_room P y G).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|O].
   - right. destruct (lin3xv4_link.even_over d r u D0 (S i) (lean_date D0 ltac:(pose proof Pm as X;pose proof Upm as Y;clear - X Y;lia) Zero) E) as (B & Ov). split;[|exact (conj B Ov)].
     destruct (lin3xw4_visit.even_slot d r u ltac:(clear - U13;lia) E) as (js & g & b' & E'). rewrite E' in EF. injection EF as _ <- _ _. reflexivity.
   - left. assert (O1:u mod 2=1) by (pose proof (Nat.mod_upper_bound u 2 ltac:(clear;lia)) as X;clear - X O;lia).
     destruct (lin3e766_view.odd_base d r u ltac:(clear - U13;lia) O1) as (j1 & G1 & b1 & E1). rewrite E1 in EF. injection EF as _ _ <- _.
     destruct (lin3e766_turn.spare_room _ _ _ _ _ _ _ Vi Pres View) as [Mn Rm]. split;[exact Mn|clear - Rm;lia]. }
 exact (lin3xv4_visit.lean_turn d r u j G a b T Vi Ra Du Li Mk (proj1 Old) Room low_toll).
Qed.
Theorem lean_kind : leanGives leanRear (lin3xv4_link.leanFront u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro v. assert (Lt:S u<D0) by (pose proof Pm as X;pose proof Upm as Y;clear - X Y;lia). pose proof (lean_date D0 Lt Zero) as H. pose proof u13 as U13.
 split;[exact (ends _ lean_turns v)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ Lo Hi. destruct (rok1 mg Mg) as (R0 & R1).
   exact (lin3ya8_z_xv4_link.lean_walk d r u D0 (S i) H mg fr lo hi R0 R1 (floor_low mg lo Lo) Hi).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ Lo Hi;destruct (rok1 mg Mg) as (R0 & R1).
   + refine (lin3ya8_z_xv4_link.lean_walk d r u (S D0) (S i) (lean_date (S D0) ltac:(clear - Lt;lia) _) mg fr lo hi R0 R1 (floor_low mg lo Lo) Hi).
     replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     refine (lin3xy0_link.lean_gone d r u D0 (S i) H Sp (two_marks d r D0 ltac:(clear - Lt U13;lia) Au Sp) _ mg fr lo hi R0 R1 (Nf eq_refl) (floor_low mg lo Lo) Hi).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Vi El Ra Du Mk money (D0-S u)) as (_ & _ & _ & Dg & _).
     replace (S u+(D0-S u)) with D0 in Dg by (clear - Lt;lia). exact Dg.
Qed.
End One.
