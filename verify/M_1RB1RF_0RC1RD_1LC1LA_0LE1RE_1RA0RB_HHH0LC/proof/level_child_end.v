(* A child crosses the suffix, its parent dies, and a line starts. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require child_gap line_ready wake_level_end contact_over.
From L3 Require Import level_wake margin_law stack_tower.
Import level_wake margin_law register_state machine_rules child_gap suffix_cross suffix_short register_end contact_height
 wake_level_end.wake_level_count.
Local Open Scope nat_scope.
Lemma len_between s e len W G r X kd hd y b :
 raw_register.Rep s W G -> reading_step.Law s len e -> (1<=r)%Z -> (0<=X)%Z -> margin r X kd hd y b e ->
 (Z.of_nat len<=p4 (y+9))%Z.
Proof.
 intros HR L R HX M. destruct (margin_rate.margin_window r X kd hd y b e R HX M)
   as (H1 & I1 & -> & _ & HH & Win & _).
 destruct s as [[[k0 H0] q0] I0].
 destruct (reading_step.rep_up _ _ _ _ _ _ HR) as [_ UP].
 pose proof (reading_step.phi_ge (k0,H0,q0,I0)) as PG. cbn [reading_step.szS] in PG.
 pose proof (reading_step.phi_le kd H1 y I1 HH) as PL. unfold reading_step.Law in L. cbn [reading_step.ivS] in L.
 pose proof (register_size.four_pos q0). pose proof (register_size.four_pos y). rewrite p4plus. change (p4 9) with 262144%Z. lia.
Qed.
(* At the start of a line the height minus one fixes the width of the
   short suffix. The only other datum from the child is its kind. *)
Theorem paid_end m obj len st r X k v b : let res:=line_ready.resOf m in
 Nat.even m=false -> reading_step.StepOKL (scE m) obj len st ->
 (1<=r)%Z -> (0<=X)%Z -> margin r X k (exitHead 0 k) (S v) b st ->
 contact_height.endWin m v ->
 exists dst,leftC m (obj 0inf) -[tm]->+ dst /\ line_ready.lineStart m dst.
Proof.
 intros res Odd HS Hr HX HM Hy.
 assert (Len:(Z.of_nat len<=p4 (S v+9))%Z).
 { destruct (level_wake.wc_rep m) as (x & HRp & _).
   exact (len_between _ _ _ _ _ _ _ _ _ _ _ HRp (reading_step.StepOKL_law _ _ _ _ _ _ HS HRp) Hr HX HM). }
 assert (Lo:res+20<=v) by (pose proof (contact_height.window true m v Hy) as Win;cbv beta iota zeta in Win;unfold res,line_ready.resOf;clear - Win;lia).
 (* the reserve of the opening is above everything that the parent takes *)
 assert (Low:3*qE m+7<=res).
 { destruct (root_row.farE_balance (level_number.level m) (child_enter.exitSize m) m
     ltac:(pose proof (child_enter.line_sizes m);lia)) as (E & _).
   pose proof (child_enter.line_sizes m) as D. cbv zeta in D. unfold line_descent.t0 in D.
   rewrite (register_late.lp_S (S _)) in D. unfold res,line_ready.resOf. lia. }
 pose proof (register_size.compare_p4 _ _ Low) as C. pose proof (four_pos res) as P0.
 pose proof (register_size.compare_p4 (res+6) (S v-15) ltac:(lia)) as Up. rewrite p4plus in Up. change (p4 6) with 4096%Z in Up.
 destruct (margin_end r X k (exitHead 0 k) (S v) b st Hr HX ltac:(lia) ltac:(destruct k;cbn;lia) HM) as (_ & _ & _ & _ & HE & ((Lg & Hg) & _) & _).
 pose proof (short_tail r X k v b st HM) as Tape.
 destruct (child_gap m obj len st _ Odd HS HE ltac:(lia) Tape) as (dst & h & Run & Hh & Gap).
 exists dst. split;[exact Run|]. exists h,k,v. split;[exact Gap|]. split;[unfold line_descent.ample;fold res;lia|]. split;[|exact Hy].
 pose proof (register_size.compare_p4 res (S v) ltac:(lia)). replace (v+12) with (S v+9+2) by lia. rewrite (p4plus (S v+9) 2).
 change (p4 2) with 16%Z. rewrite (p4plus (S v)) in *. change (p4 9) with 262144%Z in *. lia.
Qed.
Local Opaque row_turns.lastTurnO.
(* All children end alike, level 4 included. The child has read the whole tape, its parent dies and leaves the start of a line, and
   that goes to the last turn of its root. *)
Theorem child_end m mid : Nat.even m=false -> route_form.meets false m (rear_enter.ended false m) 0inf mid ->
 exists dst,mid -[tm]->+ dst /\ stack_tower.atLast true m (tailWidth m) dst.
Proof.
 intros Odd (X & (o & l & s & Run & -> & v & k & b & r & Win & Rr & M) & ->).
 destruct (paid_end m o l s r 0 k v b Odd Run Rr (Z.le_refl _) M Win) as (c & Open & Start).
 destruct (line_ready.line_ready m c Start) as (dst & Down & Ten).
 exists dst. exact (conj (progress_trans _ _ _ _ Open Down) Ten).
Qed.
