(* lin3ze2_missed, by hand (stage lin3ze2): THE SLOT OF A MISSED ROW (price over AP, unpaid; lin3xz1_miss.missDate, lin3xz1_far.farDate) READ BY THE CHILD: from KE / KV (zeroReadX, exit leanFront) and from F1 (oneRead, exit missF1).
   The row (d,r) and the date are arguments; no level, no cap, no test. *)
From L3 Require lin3x11_debris lin3f27_link lin3ze2_read lin3ya4_short0 lin3xz1_miss lin3xz1_far lin3xz1_read1 lin3xz4_read lin3xt2_read lin3xx3_fit lin3xv9_read lin3xv7_read lin3xv7_num lin3ya4_lean0 lin3xv4_visit lin3xv4_link lin3xv4_read lin3e729_caller lin3e570_row lin3xs6_z_f10_guard lin3e105_skel lin3e716_rear lin3xw8b_num lin3xz1_drops.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e93_sweep lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 valueAt tollL lin3e659_bound.wideMarker lin3e729_caller.returnFields lin3e570_row.rowPrice.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation zeroReadX := lin3ya4_short0.zeroReadX.
Local Notation oneRead := lin3ya4_short0.oneRead.
Section Far.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : lin3xz1_far.farDate d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Theorem far_reads mg : rOK mg -> rOK (mg+1) -> zeroReadX P (lin3xv4_link.leanFront x) slot mg /\ oneRead P (lin3xz1_miss.missF1 x) slot mg.
Proof.
 intros R0 R1. pose proof H as (R & (_ & D4 & _) & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big.
 pose proof (lin3xz1_far.slot_ok d r x i f H) as Sl. destruct (lin3xz1_far.drop_nums d r x i f H) as (N3 & N4).
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & F0 & F1).
 destruct (lin3xz4_read.tail_ok P f _ y G Fo Rs Big A B N3 N4) as (Fl & Ll & Lr). pose proof (lin3xz4_read.rest_low P f _ y G Fo Big N3 Gg) as Rf. pose proof (lin3xz4_read.rest_res P f _ y G Big N3 Gg) as Rr.
 split;intros w s Q Lim St.
 - rewrite <-F0. destruct (lin3ze2_read.lean_zeroX P f Fo _ y G mg sa sb w s Big N3 Fl Ll Lr Rf Rr R0 R1 Rd Q ltac:(lia) St) as (o & l & e & z & Run & M & Wz & D). exists o,l,e,z. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - rewrite <-F1. destruct (lin3ze2_read.lean_one P f Fo _ y G mg sa sb w s Big D4 N3 Fl Ll Lr Rf Rr R0 R1 Rd Q ltac:(lia) St) as (o & l & e & z & Run & M & Wz & D). exists o,l,e,z. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
Qed.
End Far.
Section Miss.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_miss.missDate d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Theorem miss_reads mg : rOK mg -> rOK (mg+1) -> zeroReadX P (lin3xv4_link.leanFront x) slot mg /\ oneRead P (lin3xz1_miss.missF1 x) slot mg.
Proof.
 intros R0 R1. pose proof H as (R & (_ & D4 & _) & _ & _ & _ & _ & _ & _ & Hb & _). pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big. pose proof (lin3xz1_miss.low_band d r x i H) as Lo.
 pose proof (lin3xz1_miss.slot_ok d r x i H) as Sl. destruct (lin3xz1_miss.drop_nums d r x i H) as (N3 & N4).
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & F0 & F1).
 pose proof (lin3xz1_drops.half_floor P ltac:(lia)) as Fo.
 destruct (lin3xt2_read.tail_ok P _ y Big Lo Hb N3 N4) as (Fl0 & Ll & Lr).
 pose proof (lin3f27_link.p4_nonneg (P-10)) as N0.
 assert (Hl:(p4 (P/2)<=p4 (P-10))%Z) by (apply lin3x11_debris.p4_mono;pose proof (Nat.div_mod_eq P 2);lia).
 assert (Pu:(p4 P<=p4 (Pnx P))%Z) by (apply lin3x11_debris.p4_mono;unfold Pnx;lia).
 assert (Hp:(p4 (P/2)<=p4 P)%Z) by (apply lin3x11_debris.p4_mono;pose proof (Nat.div_mod_eq P 2);lia).
 assert (Fl:Forall (lin3xx3_fit.fitF P (P/2)) (sixGap P::lin3xt2_read.tailGs P (lin3e716_rear.fall d y) y)).
 { constructor;[exact (lin3xv9_read.six_fit P P ltac:(lia) ltac:(pose proof (Nat.div_mod_eq P 2);lia) (le_n _))|]. eapply Forall_impl;[|exact Fl0]. intros h Hh. cbv beta in Hh. unfold lin3xx3_fit.fitF. lia. }
 assert (Rf:lin3xx3_fit.fitF P (P/2) (Z.to_N (Z.of_N G-4*(tollL P-y)-12))) by (unfold lin3xx3_fit.fitF;lia).
 assert (Rr:lin3e105_skel.rN (Z.to_N (Z.of_N G-4*(tollL P-y)-12))=lin3e105_skel.rN G).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   replace (Z.of_N G-4*(tollL P-y)-12)%Z with (Z.of_N G+(-(tollL P-y)-3)*4)%Z by ring. apply Z_mod_plus_full. }
 split;intros w s Q Lim St.
 - rewrite <-F0. destruct (lin3ze2_read.lean_zeroX P _ Fo _ y G mg sa sb w s Big N3 Fl Ll Lr Rf Rr R0 R1 Rd Q ltac:(lia) St) as (o & l & e & z & Run & M & Wz & D). exists o,l,e,z. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - rewrite <-F1. destruct (lin3ze2_read.lean_one P _ Fo _ y G mg sa sb w s Big D4 N3 Fl Ll Lr Rf Rr R0 R1 Rd Q ltac:(lia) St) as (o & l & e & z & Run & M & Wz & D). exists o,l,e,z. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
Qed.
End Miss.
