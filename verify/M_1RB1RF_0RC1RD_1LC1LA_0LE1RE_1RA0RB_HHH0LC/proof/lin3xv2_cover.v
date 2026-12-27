From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget
 e307_to_xi2_seed e343_to_e695_law e38_to_e772_index e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head
 e499_to_e512_hit e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e714_to_x04_gap e732_to_v12_mid
 e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e764_to_xy4_read e774_to_xf2_cut e774_to_xy4_slot2
 e786_to_v10_fold e83_to_e89_tokj ex4_to_xv5_root f17_to_h93_rows i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face
 i12_to_w12_guards i47_to_v14_pinchs v15_to_x01_empty v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg w22_to_xh1_guard w27_to_xt0_tall
 w41_to_xt7_root x11_to_xt2_root x11_to_xv9_layers xi2_to_xt2_prod.
From BusyCoq Require BB62 TM.
From L3 Require lin3e93_sweep lin3v18_second lin3w11_size lin3e9_unit.
From L3 Require lin3e41_tow lin3e221_loop.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e705_end.
Import lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll lin3f01_enter.trainRuns
 lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation StopOK := lin3xs4_stop.StopOK.
(* Three cases of the root of a regular level that the laws in lin3xt2_prod leave out, as inequalities between the contact x = lin3x05_guard.contact k, X
   = 4^P (P = upperP k) and the charge A = 12 P + 16 + 4 x (GAP_mid_one, GAP_miss_odd, GAP_miss_even). Later files treat them;
   lin3ya6_level6.root_classes11 covers every root.
   old_walk : every root part of the product form in lin3xs4_product is a root part here, given the stop. *)
Section Gaps.
Variable k : nat.
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation x := (contact k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
(* occupied root at C = 1 mod 4 in the middle band 112/15 X < A < 8 X + 3 P + 12 *)
Definition GAP_mid_one : Prop := C mod 4=1 /\ (112*X<15*A /\ A<8*X+3*Z.of_nat P+12)%Z.


(* Missing root at an odd date: AP < x < toll. *)
Definition GAP_miss_odd : Prop := C mod 2=1 /\ (lin3e9_unit.AP P<x<lin3e227_upper.tollL P)%Z.
(* Missing root at an even date with 10.66 X < x < toll. *)
Definition GAP_miss_even : Prop := C mod 2=0 /\ (1066*X<100*x /\ x<lin3e227_upper.tollL P)%Z.

End Gaps.


(* The root is first at the date C or it is not. *)
Lemma first_dec k C : lin3e695_law.rootFirst k C \/ ~lin3e695_law.rootFirst k C.
Proof.
 unfold lin3e695_law.rootFirst. cbv zeta. set (a:=lin3e227_upper.tollL _). set (b:=lin3e570_row.rowPrice _ _ _). set (c:=lin3e9_unit.AP _).
 destruct (Z_le_gt_dec a b);[left;left;assumption|]. destruct (Nat.eq_dec (C mod 2) 1) as [E|E];[|right;intros [H|[H _]];[lia|contradiction]].
 destruct (Z_lt_le_dec c b);[left;right;split;assumption|right;intros [H|[_ H]];lia].
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Hypothesis (Kz:k=z+7).
Lemma K7 : 6<=k. Proof. clear - Kz. lia. Qed.
(* Every root part of the product form is a root part here, given the stop. The size of the guard comes from the sizes of the stop. *)
Lemma old_walk mm R : StopOK n z mm -> lin3xs4_product.RootOK n0 mm R -> lin3xt2_prod.WalkG n0 mm (lin3xt2_prod.ofOld n0 R).
Proof.
 intros St Ro. pose proof Ro as ((U0 & Up) & Uq & Hh & Fr & Pay & Gd).
 destruct St as (M & fr & qe & h & Lv & Sz). destruct Sz as (Nf & Hh' & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 apply (lin3xt2_prod.old_root n0 mm R Mm Ro).
 destruct (lin3w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 destruct (Gd FE (Pnx P+39) 0 ltac:(discriminate) (le_n _)) as (_ & _ & _ & _ & Gv & _);[|exact Gv].
 assert (Gn:rowGrow d r (lin3xs4_product.rU R) mm<=rowGrow d r C mm+1).
 { destruct (Nat.eq_dec (lin3xs4_product.rU R) C) as [E|E];[rewrite E;lia|]. replace (lin3xs4_product.rU R) with (S C) by lia. replace mm with (S (mm-1)) by lia. apply lin3w29_pinch.grow_next. lia. }
 clear - S1 S4 Lu Gn. lia.
Qed.
(* The root date is odd: 1 or 3 mod 4. *)

Lemma odd_mod4 : C mod 2=1 -> C mod 4=1 \/ C mod 4=3.
Proof. intro O. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia. Qed.
Lemma X_big : (3*Z.of_nat P+12<8*4^Z.of_nat P)%Z.
Proof. pose proof (lin3xe3_root.big_up k K7) as B. pose proof (lin3w22_mid.upper_big k K7) as U. lia. Qed.

End Cover.
