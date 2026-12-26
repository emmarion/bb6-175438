(* lin3ya0_z_ex4_reg: lin3ex4_reg, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3ex4_pass lin3xs6_z_ex4_pass lin3ex4_root lin3ya0_z_ex4_root lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3ex4_reg.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition dateK (k:nat) (r:RegLevel) : bool := match gR r with
 | Low => if (gC r mod 4=?1)%Z then true else extraT k r | Mid => extraT k r | High => (gC r mod 4=?1)%Z | _ => true end.
Definition prodT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in lin3ex4_pass.stopR k (gS r) &&& rootK r &&& commonT n0 z r &&& dateK k r.
Theorem prod_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> prodT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold prodT in H. cbv zeta in H. apply both in H. destruct H as (H & D). apply both in H. destruct H as (H & T). apply both in H. destruct H as (R & B).
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & _ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 destruct (lin3xs6_z_ex4_pass.stop_pass n0 z (gS r) Kz Z1 P R SP) as (M & fr & qe & h & LP & Sz).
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
