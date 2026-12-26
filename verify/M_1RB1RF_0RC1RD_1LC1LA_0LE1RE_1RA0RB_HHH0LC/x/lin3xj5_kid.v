From BusyCoq Require BB62 TM.
From L3 Require lin3e35_kap lin3e83_law lin3e437_six lin3e554_source lin3e653_start lin3e699_guard lin3e729_caller lin3e787_stop lin3f01_guard lin3f03_guard lin3f27_link lin3i22_rear lin3v05_end lin3w23_marker lin3w32_cthree lin3w43_face lin3w43_root lin3w48_c_w12_level lin3w48_c_w14_dec lin3w48_c_w14_facts lin3w48_c_w43_level lin3x04_exits lin3x04_stop lin3x05_child lin3x05_guard lin3x05_law lin3x05_stopf lin3x32_frame lin3xd8_reg lin3xh1_contact lin3xh1_reg lin3xh1_root lin3xj5_step lin3y03_kid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e223_place lin3e35_kap lin3e83_law lin3e257_measured lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level lin3w48_fast lin3ex4_kid.
Local Open Scope nat_scope.
(* lin3xj5_kid: CHILD level (0 mod 4), stop One / Three / Four / Full, root OCCUPIED with contact charge in 120..240 (kind High, 15 A / X with X = 4^P) at a root date 1 mod 4, row two Paid:
   lin3w43_one.high_one (level 87's merge; it does not mention the route) wired into the child step.  n0 = level - 5, z = level - 7; the tests inside take the LEVEL VALUE.
   One level step; nothing here says that the machine never halts. *)
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
(* the stop behind the merge: lin3ex4_kid.stop_occ with the two facts it takes from occCase *)
Theorem stop_high n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopO s=true -> stopP k s -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (dP (lowD k 3)))%Z -> lin3x05_child.occGap k ->
 exists mode,lin3x05_child.siteLawO n mode /\ lin3x05_child.childStopO n mode (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 pose proof (lin3x04_stop.turns_any n z (18+4*q) Ek ltac:(clear;fold k q;lia)) as U18. pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20.
 pose proof (proj2 (proj1 (size_ok k s K))) as Cb.
 destruct s;try discriminate So;cbn [stopP] in SP;cbv zeta in SP;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in *.
 - destruct SP as (Cs & Ta). exists lin3e787_stop.CrossOne. split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og (lin3x04_exits.one_exit n K K4 Cs Ta U18) U18).
 - destruct SP as (Cs & Ta). exists lin3e787_stop.CrossThree. split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og (lin3w32_cthree.three_exit n K K4 Cs Ta U20) U20).
 - destruct SP as (Cs & Ta). exists lin3e787_stop.CrossFour. split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3x05_stopf.occ_stop_four n K K4 Cs Ta Lm Odd Ca Og).
 - pose proof (proj1 SP) as B. exists lin3e787_stop.MergeTwo. split;[exact (occ_law_merge n K K4 B)|].
   exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og (lin3x04_exits.merge_exit n K K4 B U20) U20).
Qed.
(* contact charge to 16 X is contact to 4 X, what the walk behind the root (lin3x05_child.head_occ) asks *)
Theorem high_four k : lin3w48_c_w43_level.highBand k -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros [_ Hi]. change (upperP k) with (dP (lowD k 3)). unfold lin3e772_index.chargeAt in Hi.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(lia) ltac:(lia)). lia.
Qed.
Definition kidH (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 stopO (gS r) &&& lin3xh1_reg.isHigh r &&& Nat.eqb (k mod 4) 0 &&& (gC r mod 4=?1)%Z &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&& ogapT k (gC r).
Section Kid.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Theorem h_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidH n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidH in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A2,A3.
 destruct (reg_parts n0 z r A1) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A3;lia).
 unfold lin3xh1_reg.isHigh in A6. destruct (gR r) eqn:Er;try discriminate A6. unfold rowsP in Rw. destruct (gW r) eqn:Ew;try discriminate A6.
 unfold rootP in RP. cbv zeta in RP. pose proof (high_four k RP) as Cc.
 pose proof (mod_date _ r 1 V A4) as M.
 assert (Bw:lin3xh1_contact.highW k).
 { destruct RP as [Lo Hi]. split;[exact Lo|]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(clear;lia) ltac:(clear;lia)) as Pw. cbv zeta. clear - Hi Pw. lia. }
 destruct (lin3xh1_root.facts_w k K M Bw) as (Pr & XA & _).
 destruct (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw) as (_ & St & S2 & _).
 pose proof (lin3w48_c_w12_level.level_entry k z _ _ _ _ _ _ K Kz EX EF Rw) as EP.
 pose proof (lin3w48_c_w14_dec.ends_of n z _ _ _ _ _ _ Kz K EX EF Rw A2) as SE.
 pose proof (ogap_ok k (gC r) K Pk V A) as Og.
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 destruct (stop_high n z (gS r) Kz A5 Pk H SP (proj1 Pr) XA Og) as (mode & Law & Stop).
 destruct (lin3xj5_step.child_step_genH n0 z mode _ _ src Kz A5 Z1 Zc C0 Hh EP S2 (lin3w43_face.enter_high n K M Pr) Law Stop M C12 Cc Cq4 St SE
  (lin3w48_c_w14_dec.child_dec n z _ _ _ _ _ _ Kz K EX EF Rw A0 _ Fl) Start Nx) as (d & R & O & Hd).
 exists d. split;[exact R|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact O|exact Hd].
Qed.
End Kid.
(* one checker: the new child branch in front of lin3xd8_reg.allR on the child, lin3xh1_reg.allH on pinch and fold *)
Definition allK (n0 z:nat) (r:RegLevel) : bool := if Nat.eqb (level (S n0) mod 4) 0 then (if kidH n0 z r then true else lin3xd8_reg.allR n0 z r) else lin3xh1_reg.allH n0 z r.
Theorem allK_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allK n0 z r=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n0) (S z) false (Wk (S (S n0)) (S z)) dst.
Proof. intros Start Nx H M. unfold allK in H. rewrite (proj2 (Nat.eqb_neq _ _) M) in H. exact (lin3xh1_reg.allH_level n0 z r src Start Nx H M). Qed.
Theorem allK_line n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allK n0 z r=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H M. unfold allK in H. rewrite (proj2 (Nat.eqb_eq _ _) M) in H.
 destruct (kidH n0 z r) eqn:E;[exact (h_line n0 z r src Start Nx E)|exact (lin3xd8_reg.all_lineR n0 z r src Start Nx H M)].
Qed.
Theorem allK_keep n0 z r : lin3xd8_reg.allR n0 z r=true -> allK n0 z r=true.
Proof. intro H. unfold allK. destruct (Nat.eqb (level (S n0) mod 4) 0);[destruct (kidH n0 z r);[reflexivity|exact H]|exact (lin3xh1_reg.allH_keep n0 z r H)]. Qed.
Theorem allK_keepH n0 z r : level (S n0) mod 4<>0 -> lin3xh1_reg.allH n0 z r=true -> allK n0 z r=true.
Proof. intros M H. unfold allK. rewrite (proj2 (Nat.eqb_neq _ _) M). exact H. Qed.
