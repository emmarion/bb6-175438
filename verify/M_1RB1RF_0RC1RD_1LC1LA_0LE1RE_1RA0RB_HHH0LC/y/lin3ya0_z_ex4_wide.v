(* lin3ya0_z_ex4_wide: lin3ex4_wide, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e83_law lin3ex4_all lin3ya0_z_ex4_all lin3ex4_kid lin3ya0_z_ex4_kid lin3ex4_ohead lin3xs6_z_ex4_ohead lin3ex4_ostep lin3xs6_z_ex4_ostep lin3ex4_ostop lin3xs6_z_ex4_ostop lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w22_mid lin3w41_band lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w37_level lin3ya0_z_w48_c_w37_level lin3w48_c_w41_level lin3ya0_z_w48_c_w41_level lin3w48_fast lin3ya0_z_w48_fast lin3x05_case lin3x05_guard lin3xs6_z_x05_guard lin3x05_site lin3x32_frame lin3xs6_z_x32_frame lin3y03_gap lin3ya0_z_y03_gap lin3y03_kid lin3ya0_z_y03_kid lin3y03_level lin3ya0_z_y03_level lin3y03_num lin3ya0_z_y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3ex4_wide.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3xs6_z_v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Definition kidW (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 stopW (gS r) &&& rootW (gC r mod 4) (gR r) (gW r) &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 ogapT k (gC r) &&& match gS r with Lift => liftT k (gQ r) | _ => true end &&&
 (if (gC r mod 4=?3)%Z then cutE (direct k (scaleT k) 0) (row 0 r) (callZ r+2)%Z (scaleT k) else true).
Section Kid.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
Ltac fin X := let d:=fresh "dst" in let R:=fresh "R" in let O:=fresh "O" in let H:=fresh "Hd" in destruct X as (d & R & O & H);exists d;split;[exact R|];unfold lin3xs6_z_x32_frame.lineEntry;do 5 eexists;split;[exact O|exact H].
Theorem w_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidW n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidW in H. cbv zeta in H.
 do 9 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A6. apply Z.leb_le in A4,A5.
 destruct (reg_parts n0 z r A3) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=Z.of_nat z)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A5;lia).
 assert (Pw:paidRow (gW r)=true) by (unfold rootW in A7;apply Bool.andb_true_iff in A7;exact (proj1 A7)).
 destruct (rows_std n0 z r Kz K Zc EX EF A2 Fl Pw Rw A4) as (S2 & St & SE & _ & EP & Rows).
 pose proof (ogap_ok k (gC r) K Pk V A1) as Og.
 assert (Lf:lin3w41_band.liftFour k q /\ 0<lastMark k (S q)).
 { destruct (gS r);try discriminate H;cbn [stopP] in SP;cbv zeta in SP.
   - split;[exact (lin3w41_band.lift_wide k q SP)|exact (proj2 (proj2 (lin3w48_c_w37_level.wide_sides n z Kz Pk SP)))].
   - split;[exact SP|exact (lift_ok k (gQ r) K Pk VQ A0)]. }
 destruct Lf as (Lf & Mk). destruct (lin3w48_c_w41_level.lift_sides n z Kz) as (Rm & U4).
 destruct (size_ok k Wide K) as (C0 & Hh). cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in C0,Hh.
 destruct (Rows lin3v23_rows.lowaS lin3v23_head.lowbZ (18+4*q) (PK k+4) (proj2 Hh)) as (fo & ws & yhi & RZ). clear Rows.
 unfold rootP in RP. cbv zeta in RP. unfold rootW in A7. rewrite Pw in A7.
 assert (Md:(C mod 4=1 /\ lin3x05_case.lowBand k) \/ (C mod 4=3 /\ (gC r mod 4=3)%Z /\ (lin3x05_case.lowBand k \/ lin3w22_mid.midBand k))).
 { destruct (mod_all n0 r V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A7;destruct (gR r);try discriminate A7;auto 6. }
 destruct Md as [(M & LB)|(M & Mz & B)].
 - destruct (lin3x05_case.case_one k K M LB) as (OC & Cc).
   pose proof (lin3xs6_z_ex4_ostop.occ_lift_stop n z Kz A6 Lf Rm U4 Mk OC Og) as Stop.
   fin (lin3xs6_z_ex4_ostep.child_step_sizedOX _ _ n0 z _ (18+4*q) (3*P+9) (PK k+4) _ _ fo ws yhi src Kz A6 Z1 (proj2 C0) (le_n _) Hh EP S2 OC (lin3ex4_ostop.occ_lift_law n z Kz A6 Lf Rm Mk OC)
    (lin3xs6_z_ex4_ohead.head_occX n z _ (18+4*q) (PK k+4) Kz C0 Stop M C12 Cc Cq4 St SE) RZ Start Nx).
 - assert (X:lin3x05_site.occCase k /\ (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z).
   { destruct B as [B|B];[exact (lin3x05_case.case_three_low k K M B St)|exact (lin3x05_case.case_three_middle k K M B St)]. }
   destruct X as (OC & Cc). rewrite Mz in A. change (3=?3)%Z with true in A. cbv iota in A. rewrite cut_e in A.
   assert (V2:Z.of_nat (lin3e653_start.horizonX k)=row 0 r).
   { unfold rowsP in Rw. destruct (gW r);try discriminate Pw;[exact (proj1 (lin3ya0_z_w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw))|exact (proj1 (lin3ya0_z_w48_c_w37_level.second_only n _ _ _ K EX EF (proj1 Rw) A4))]. }
   pose proof (lin3xs6_z_ex4_ostop.occ_lift_stop n z Kz A6 Lf Rm U4 Mk OC Og) as Stop.
   fin (lin3xs6_z_ex4_ostep.child_step_sizedOX6 _ _ n0 z _ (18+4*q) (6*P+18) (PK k+4) _ _ fo ws yhi src Kz A6 Z1 (proj2 C0) (le_n _) Hh EP S2 OC (lin3ex4_ostop.occ_lift_law n z Kz A6 Lf Rm Mk OC)
    (lin3xs6_z_ex4_ohead.head_occ3X n z _ (18+4*q) (PK k+4) Kz C0 Stop M C12 Cc Cq4 St (ends_X n _ _ _ K C12 M EX EF V2 SE A)) RZ Start Nx).
Qed.
End Kid.
Definition allW (n0 z:nat) (r:RegLevel) : bool := if kidW n0 z r then true else lin3ya0_z_ex4_all.allT n0 z r.
Theorem all_levelW n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allW n0 z r=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n0) (S z) false (Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H M. unfold allW in H. destruct (kidW n0 z r) eqn:E;[|exact (lin3ya0_z_ex4_all.all_level n0 z r src Start Nx H M)].
 exfalso. apply M. unfold kidW in E. cbv zeta in E. do 7 (apply both in E;destruct E as (E & _)). apply both in E. exact (proj1 (Nat.eqb_eq _ _) (proj2 E)).
Qed.
Theorem all_lineW n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allW n0 z r=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H M. unfold allW in H. destruct (kidW n0 z r) eqn:E;[exact (w_line n0 z r src Start Nx E)|exact (lin3ya0_z_ex4_all.all_line n0 z r src Start Nx H M)].
Qed.
End WidthS.
