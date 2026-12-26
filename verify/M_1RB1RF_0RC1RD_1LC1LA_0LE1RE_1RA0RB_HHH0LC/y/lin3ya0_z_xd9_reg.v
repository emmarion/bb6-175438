(* lin3ya0_z_xd9_reg: lin3xd9_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3f27_link lin3xs6_z_f27_link lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3w48_c_w18_low lin3ya0_z_w48_c_w18_low lin3w48_c_w17_step lin3ya0_z_w48_c_w17_step lin3w54_wfast lin3ya0_z_w54_wfast lin3w54_wlevel lin3ya0_z_w54_wlevel lin3e668_law lin3e671_law lin3e83_law lin3e787_stop lin3ex4_pass lin3xs6_z_ex4_pass lin3ex4_root lin3ya0_z_ex4_root lin3i22_rear lin3v05_end lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3xd9_band lin3xd9_site lin3xd9_pass lin3xs6_z_xd9_pass.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast lin3ex4_reg lin3ya0_z_ex4_reg.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xd9_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation F1 := lin3f27_link.F1.
Definition mergeT (k:nat) (Q:Z) : bool := (1<=?Q)%Z &&& leT k Q (160160*1021) 33000 &&& geT k Q (64*1021) 13.
Definition commonM (n0 z:nat) (r:RegLevel) : bool :=
 let k:=level (S n0) in sizeT k z r &&& mergeT k (gQ r) &&& rootT k (gR r) (gC r) &&& rowsT k z r.
Lemma mergeT_ok k Q : 7<=k -> mergeT k Q=true -> Z.of_nat (lastTurn k)=Q /\ lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossTwo /\ lin3xd9_site.mergeBand k (lastTurn k).
Proof.
 intros K H. unfold mergeT in H. apply both in H. destruct H as (H & B). apply both in H. destruct H as (Q1 & A). apply Z.leb_le in Q1.
 apply (le_ok k Q K Q1) in A;[|discriminate|discriminate]. apply (ge_ok k Q K Q1) in B;[|discriminate|discriminate].
 pose proof (q_val Q Q1) as V. pose proof (q_succ Q Q1) as Sq.
 assert (Bd:lin3xd9_site.mergeBand k (Z.to_nat Q)) by (unfold lin3xd9_site.mergeBand,lin3xd9_band.mergeBandY;clear - A B;lia).
 rewrite Sq in Bd. destruct (lin3xd9_pass.merged_stop k (Z.to_nat (Q-1)) K Bd) as (E & St). rewrite E. split;[rewrite <-Sq;exact V|exact (conj St Bd)].
Qed.
Section RegL.
Variables (n0 z:nat) (r:RegLevel).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation X := (scaleT k).
Local Notation F := (callZ r).
Local Notation U2 := (row 0 r).
Local Notation U3 := (row 1 r).
Local Notation U4 := (row 2 r).
Local Notation us := (above z r).
Lemma merged_parts : commonM n0 z r=true ->
 (k=z+7 /\ 1<=z /\ (Z.of_nat z+16<=Z.of_nat z+16)%Z) /\ (Z.of_nat C=gC r /\ Z.of_nat q=gQ r /\ C+3<=q /\ 2*(8*k+64)<=C) /\ (64<=pK k)%Z /\ (lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo /\ lin3xd9_site.mergeBand k q) /\ rootP k (gR r) /\
 pK k=X /\ Z.of_nat (finalK k)=F /\ rowsP n0 z r /\ lin3w48_c_w12_level.fronts U4 us z=F1.
Proof.
 intro H. unfold commonM in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (Sz & St).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (mergeT_ok k (gQ r) K St) as (VQ & SP). destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 split;[exact (conj Sz (conj A5 A4))|]. split;[split;[exact V|split;[exact VQ|split;[clear - V VQ A2;lia|clear - V A3;lia]]]|]. split;[exact P|]. split;[exact SP|]. split;[exact RP|].
 split;[exact (scale_ok k)|]. split;[exact (final_ok k (gC r) ltac:(clear - A3;lia) V)|].
 unfold rowsT in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Fr & Rw). split;[|exact (front_ok _ _ _ Fr)].
 unfold rowsP. destruct (gW r);[|apply both in Rw;destruct Rw as (Rw & R2);apply both in Rw;destruct Rw as (R0 & R1);rewrite paid_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite odd_eq in R1|apply both in Rw;destruct Rw as (R1 & R2);rewrite low_eq in R1| |apply both in Rw;destruct Rw as (R1 & R2);rewrite cut_e in R1].
 - rewrite <-level_eq. exact Rw.
 - rewrite <-rest_eq. apply Z.leb_le in R0. exact (conj R1 (conj R2 R0)).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-rest_eq. exact (conj R1 R2).
 - rewrite <-lin3ya0_z_w54_wfast.levelE_eq. exact Rw.
 - rewrite <-restU_eq. exact (conj R1 R2).
Qed.
End RegL.
Definition prodM (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in Nat.eqb (k mod 4) 3 &&& rootK r &&& commonM n0 z r &&& dateK k r.
Theorem merged_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> prodM n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold prodM in H. cbv zeta in H. apply both in H. destruct H as (H & D). apply both in H. destruct H as (H & T). apply both in H. destruct H as (R & B).
 destruct (merged_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & _ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 destruct (lin3xs6_z_xd9_pass.merged_stop_pass n0 z Kz Z1 (proj1 (Nat.eqb_eq _ _) R) (proj1 SP) (proj2 SP)) as (M & fr & qe & h & LP & Sz).
 unfold rootK in B. unfold dateK in D. unfold rowsP in Rw. destruct (gR r),(gW r);cbv beta iota in B;try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
 - exact (lin3ya0_z_ex4_root.first_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ya0_z_ex4_root.first_tight n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw))).
 - exact (lin3ya0_z_ex4_root.first_odd2 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq (proj1 Rw) (proj2 Rw)).
 - exact (lin3ya0_z_ex4_root.first_even3 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ya0_z_ex4_root.first_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ya0_z_ex4_root.first_tight n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw))).
 - exact (lin3ya0_z_ex4_root.first_odd2 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq (proj1 Rw) (proj2 Rw)).
 - exact (lin3ya0_z_ex4_root.first_even3 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ya0_z_ex4_root.extra_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx (proj1 RP) (proj2 RP) Rw).
 - exact (lin3ya0_z_ex4_root.void_paid n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Rw).
 - exact (lin3ya0_z_ex4_root.void_odd2 n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP (proj1 Rw) (proj2 Rw)).
 - destruct (gC r mod 4=?1)%Z eqn:D1.
   + exact (lin3ya0_z_ex4_root.occ_one n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx (mod_date _ r 1 V D1) RP Rw).
   + destruct (extra_ok _ r V D) as (C3 & Ex). exact (lin3ya0_z_ex4_root.occ_three n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P EX EF Fl LP Sz Start Nx C3 (or_introl RP) Rw Ex).
 - destruct (extra_ok _ r V D) as (C3 & Ex). exact (lin3ya0_z_ex4_root.occ_three n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P EX EF Fl LP Sz Start Nx C3 (or_intror RP) Rw Ex).
 - exact (lin3ya0_z_ex4_root.occ_high n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx (mod_date _ r 1 V D) RP Rw).
Qed.
End WidthS.
