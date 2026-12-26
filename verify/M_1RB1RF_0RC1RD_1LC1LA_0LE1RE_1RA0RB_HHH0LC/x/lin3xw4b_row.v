(* lin3xw4b_row (stage lin3xw4b): THE WHOLE-TRAIN DATE AT ROW j OF LEVEL k, any j.  Even date, 512 X < 15 A, 100 x < 867 X, deepFall.
   train_date : such a row is a trainDate
   train_row  : visit (any clock, the tape leanBack P (P/2-1)) and the main register's row link (walkB, the frame of lin3xw4_link)
   rest_split : lin3xw4_row.miss_rest's whole-train case is a train row, or thinBelow (512 - 40/4^(P/2) .. 512), or thinAbove (deepFall fails: lin3xv9_deep.deep_window's windows).
   No level cap, no width. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3r_rules lin3e666_tail lin3e674_clock lin3e729_caller lin3w11_rows lin3d25_window lin3s6_kd lin3e9_inv lin3e35_hcr lin3e714_train lin3e584_row lin3e270_range lin3xw4_res lin3xw4_num lin3xw4_visit lin3xw4_read lin3xw4_link lin3xw4_row lin3xw4b_link lin3xw4b_read lin3xv9_deep lin3xv4_link lin3ya8_z_xv4_link lin3xv6_kind lin3xv6_cover lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3e775_seed lin3e772_index lin3e774_residue lin3h78_wide lin3e305_room lin3i12_fee lin3e659_bound lin3e570_row lin3e716_iter lin3e729_row lin3e729_caller lin3e227_upper lin3e9_unit lin3e38_sz lin3e35_kap lin3e108_end lin3e672_budget lin3xe3_num lin3e42_fast lin3e664_prefix lin3e636_ports lin3e20_zone lin3f27_link lin3xs6_z_f10_guard lin3b2_rle lin3xe5_cut.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e774_residue lin3xu2_core lin3xu2_seed.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation price := lin3xv6_kind.price.
Local Notation row_miss := lin3xv6_kind.row_miss.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Opaque AP tollL lin3e570_row.rowPrice wideMarker lin3xu0_row.rU lin3xu0_row.rM lin3xu0_row.rD lin3xu0_row.rR lin3e671_law.rootDate.
Local Open Scope Z_scope.
Section Row.
Variables (k j:nat).
Hypothesis K : (7<=k)%nat.
Hypothesis J : (j+4<=k)%nat.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j))).
Definition trainPrice : Prop := 512*scale P<15*chargeAt P y /\ 100*y<867*X /\ lin3xv9_deep.deepFall P y.
Theorem train_date m : lin3xw4_row.rowDate k j m -> (rU k j mod 2=0)%nat -> trainPrice -> lin3xw4b_link.trainDate d r (rU k j) m (S j).
Proof.
 intros (Jm & Bg & Lm & Last) Ev (Hi & Lo & Dp). pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. assert (X0:0<X) by (apply Z.pow_pos_nonneg;lia). pose proof (lin3w11_rows.size_pow _ Big) as Sp.
 assert (Hy:512*X<15*(12*Z.of_nat P+16+4*y)) by (unfold chargeAt in Hi;change (scale P) with X in Hi;lia).
 destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3).
 pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
 assert (P2:(2*(P/2)<=P)%nat) by apply Nat.Div0.mul_div_le. assert (P3:(P<=2*(P/2)+1)%nat) by (pose proof (Nat.div_mod_eq P 2);pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia).
 unfold lin3xw4b_link.trainDate. cbv zeta. change (lin3e570_row.rowPrice d r (rU k j)) with y.
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
 - split;[exact Ev|]. split;[exact (lin3xw4_row.landing_of P y Rs0 ltac:(lia) ltac:(lia))|]. split;[exact Hi|]. split;[exact H2|]. split;[lia|]. split;[lia|]. split;[exact Dp|].
   apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk (rU k j) (rU k j/2)%nat (le_n _) (le_n _)).
 - split;[exact Last|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3xu0_row.row_clear k j (S (rU k j)) K J ltac:(lia)).
Qed.
Local Notation trainT m := (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.leanBack P (P/2-1)) d r (rU k j) m).
Theorem train_row m : lin3xw4_row.rowDate k j m -> (rU k j mod 2=0)%nat -> trainPrice ->
 lin3xw4b_link.trainDate d r (rU k j) m (S j) /\
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) m A -> A R (rU k j) z c -> lin3e729_caller.returnedRow d r (rU k j) z [] ->
   exists dst,c -[lin3r_rules.tm]->* dst /\ A (trainT m R) m [] dst) /\
 (forall mg fr lo hi,lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> (Z.to_nat (mg-536870912)+(Pnx P+39)<=lo)%nat -> (hi+lin3f27_link.rowGrow d r (rU k j) m+4<=lin3e714_train.limit P)%nat ->
   lin3ya8_z_xv4_link.walkB mg P (fr,3%nat) (lin3xw4b_link.trainFront (rU k j),3%nat) lo hi (lin3f27_link.rowGrow d r (rU k j) m) 1 (trainT m)).
Proof.
 intros Rd Ev Tp. pose proof (train_date m Rd Ev Tp) as H. split;[exact H|]. split.
 - intros A R z c Fl Wk St Rt. pose proof (lin3xw4b_link.old_intact d r (rU k j) m (S j) H) as Old.
   destruct (lin3xw4b_link.slot_train d r (rU k j) m (S j) H) as (js & g & b & F & Fee & _).
   pose proof H as (RA & _ & _ & Rdy & Jm & X12 & Q & Apy & _ & (_ & Ld & Hi5 & H2 & J2 & X9 & Dp & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
   destruct (lin3xw4b_link.high_slot d r (rU k j) m (S j) H) as (a & b' & G & Sl).
   pose proof (lin3xv9_deep.deep_numbers P (dh d) y a b' G (proj1 RA) (proj1 (proj2 (lin3xu0_row.row_plain k j K J))) H2 J2 (lin3xu9_cast.fam_windowed P (dh d) y W) Sl Hi5 ltac:(pose proof (lin3h78_wide.ap_form _ (proj1 RA));pose proof (lin3w11_rows.size_pow _ (proj1 (proj1 RA)));change (scale P) with X;change (price k j) with (lin3e570_row.rowPrice d r (rU k j));lia) Dp) as Nm.
   apply (lin3xw4_visit.deep_visit (fun P=>lin3xu2_row.leanBack P (P/2-1)) A d r (S j) (rU k j) m R z c Fl Wk ltac:(lia) Rdy Q ltac:(lia) Ld Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
   pose proof (proj1 (proj1 RA)) as Big. assert (Hp:(1<=P/2)%nat) by (apply Nat.div_le_lower_bound;lia).
   refine (lin3xw4_visit.train_walk d r (rU k j) V Rp Du Li Mk Old ltac:(lia) ltac:(lia) Ld H2 (P/2-1) ltac:(lia) W Hi5 _).
   change (lin3e573_order.valueAt d r (rU k j) (rU k j / 2)) with (price k j). destruct (lin3xu2_core.cascadeH P (P/2-1) y) as [ws [[[q n] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
 - intros mg fr lo hi R0 R1 Q1 Q2. exact (lin3xw4b_link.train_link d r (rU k j) m (S j) H mg fr lo hi R0 R1 Q1 Q2).
Qed.
(* the whole-train case of lin3xw4_row.miss_rest, split further *)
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
