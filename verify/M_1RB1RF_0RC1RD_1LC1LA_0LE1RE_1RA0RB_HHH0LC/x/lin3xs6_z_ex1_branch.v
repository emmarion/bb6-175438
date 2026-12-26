(* lin3xs6_z_ex1_branch: lin3ex1_branch WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex1_branch. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e671_law lin3e705_end lin3e83_law lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3v05_end lin3w02_s16gen lin3w48_c_w14_facts lin3xs6_z_w48_c_w14_facts lin3x32_frame lin3xs6_z_x32_frame lin3x47_step lin3xs6_z_x47_step lin3x48_step lin3xs6_z_x48_step lin3x48_switch.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3e137_cnt lin3y03_num lin3y03_level lin3xs6_z_y03_level lin3y03_gap lin3w48_fast lin3xs6_z_w48_fast.
From L3 Require Import lin3ex1_branch.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Definition switchT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=callZ r in
 modT k 0 &&& (gC r mod 4=?3)%Z &&& sizeT k z r &&& (1<=?gQ r)%Z &&& leT k (gQ r) (2401*1021) 472 &&& gtT k (gQ r) (2399*1021) 421 &&& evenT (S (S n0)) (gQ r) &&&
 rootT k First (gC r) &&& frontT (row 2 r) (above z r) z &&& paidF k X F (row 0 r) &&& restF k z X (row 0 r) (row 1 r) (row 2 r) (above z r) &&& lin3w48_c_w14_facts.childT k (row 2 r) (above z r) z.
Theorem switch_line n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> switchT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H. unfold switchT in H. cbv zeta in H.
 apply both in H. destruct H as (H & Ct). apply both in H. destruct H as (H & Rs). apply both in H. destruct H as (H & Pd). apply both in H. destruct H as (H & Fr).
 apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & Ev). apply both in H. destruct H as (H & B2). apply both in H. destruct H as (H & B1).
 apply both in H. destruct H as (H & Q1). apply both in H. destruct H as (H & Sz). apply both in H. destruct H as (M & M3). apply Nat.eqb_eq in M. apply Z.leb_le in Q1.
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=level (S n0)) by (clear - Sz;lia).
 destruct (switch_ok _ _ K Q1 B1 B2) as (VQ & Sw). destruct (root_ok _ First (gC r) K Ro) as (V & _).
 rewrite paid_eq in Pd. rewrite rest_eq in Rs.
 destruct (lin3xs6_z_x48_step.child_level_step_switch3 n0 z src _ _ _ _ _ _ Sz M A5 ltac:(clear - A4;lia) Sw (even_ok _ _ _ VQ Ev) (first_toll _ (gC r) K Ro)
   ltac:(clear - A3 V;lia) ltac:(clear - A2 V VQ;lia) (mod_date _ r 3 V M3) (scale_ok _) (final_ok _ (gC r) ltac:(clear - A3;lia) V) Pd Rs Ct (front_ok _ _ _ Fr) Start Nx) as (dst & Run & Out & Hand).
 exists dst. split;[exact Run|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Out|exact Hand].
Qed.
