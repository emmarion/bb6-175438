From BusyCoq Require BB62 TM.
From L3 Require lin3xe9_kid lin3xf5_kid lin3xf5_pass lin3x32_frame lin3xe9_reg lin3xe9_pass lin3ex4_reg lin3ex4_pass lin3ex4_root lin3x92_level lin3e27_geo lin3i20_start lin3e83_law lin3e699_pin lin3e93_sweep lin3w41_band lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
(* lin3xf5_reg: marker 0 of the root row gone at the date after the last turn (R in 9..20), toll paid there or not, on pinch and fold: lin3xe9_reg.zeroR with
   lin3xf5_kid.overT (price at marker 0 over AP) in the place of tollT.  n0 = level - 5, z = level - 7; overT takes the LEVEL VALUE.  One level step each. *)
Local Notation routeZ := lin3xe9_reg.routeZ.
Local Notation liftK := lin3xe9_reg.liftK.
Definition goneR (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 routeZ k &&& liftK (gS r) &&& lin3xf5_kid.overT k (gQ r) &&& lin3ex4_reg.rootK r &&& commonT n0 z r &&& lin3ex4_reg.dateK k r.
Theorem gone_reg n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> goneR n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold goneR in H. cbv zeta in H. do 5 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). rename A into D. rename A0 into T. rename A1 into B. rename A2 into Tt. rename A3 into Lk.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 assert (K:7<=level (S n0)) by (clear - Kz;lia).
 assert (Rt:level (S n0) mod 4=2 \/ level (S n0) mod 4=3).
 { unfold lin3xe9_reg.routeZ in H. destruct (Nat.eqb _ 2) eqn:M in H;[left;exact (proj1 (Nat.eqb_eq _ _) M)|right;exact (proj1 (Nat.eqb_eq _ _) H)]. }
 pose proof (lin3xf5_kid.over_ok (level (S n0)) (gQ r) K P ltac:(clear - VQ Cq3;lia) VQ Tt) as Ap.
 unfold stopP in SP. cbv zeta in SP. unfold lin3xe9_reg.liftK in Lk. destruct (gS r);try discriminate Lk.
 pose proof (lin3xf5_pass.gone_both n0 z Kz Z1 P Rt SP Ap ltac:(clear - Cq3;lia) Big) as LP.
 pose proof (lin3xe9_pass.size_zero n0 z Kz Z1 Rt) as Sz.
 unfold lin3ex4_reg.rootK in B. unfold lin3ex4_reg.dateK in D. unfold rowsP in Rw. destruct (gR r),(gW r);cbv beta iota in B;try discriminate B;cbn [rootP] in RP;cbv zeta in RP.
 - exact (lin3ex4_root.first_paid n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ex4_root.first_tight n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw))).
 - exact (lin3ex4_root.first_odd2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq (proj1 Rw) (proj2 Rw)).
 - exact (lin3ex4_root.first_even3 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ex4_root.first_paid n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ex4_root.first_tight n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq (proj1 Rw) (proj1 (proj2 Rw)) (proj2 (proj2 Rw))).
 - exact (lin3ex4_root.first_odd2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq (proj1 Rw) (proj2 Rw)).
 - exact (lin3ex4_root.first_even3 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Cq Rw).
 - exact (lin3ex4_root.extra_paid n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx (proj1 RP) (proj2 RP) Rw).
 - exact (lin3ex4_root.void_paid n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP Rw).
 - exact (lin3ex4_root.void_odd2 n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx RP (proj1 Rw) (proj2 Rw)).
 - destruct (gC r mod 4=?1)%Z eqn:D1.
   + exact (lin3ex4_root.occ_one n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx (mod_date _ r 1 V D1) RP Rw).
   + destruct (extra_ok _ r V D) as (C3 & Ex). exact (lin3ex4_root.occ_three n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P EX EF Fl LP Sz Start Nx C3 (or_introl RP) Rw Ex).
 - destruct (extra_ok _ r V D) as (C3 & Ex). exact (lin3ex4_root.occ_three n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P EX EF Fl LP Sz Start Nx C3 (or_intror RP) Rw Ex).
 - exact (lin3ex4_root.occ_high n0 z src _ _ _ _ _ _ _ _ _ _ Kz Z1 Zb P Big EX EF Fl LP Sz Start Nx (mod_date _ r 1 V D) RP Rw).
Qed.
(* ONE checker over the three routes for R in 9..20: contains lin3xe9_kid.goneT and lin3xf5_kid.goneAll. *)
Definition overAll (n0 z:nat) (r:RegLevel) : bool := if Nat.eqb (level (S n0) mod 4) 0 then lin3xf5_kid.goneAll n0 z r else goneR n0 z r.
Lemma reg_keep n0 z r : lin3xe9_reg.zeroR n0 z r=true -> goneR n0 z r=true.
Proof.
 intro H. unfold lin3xe9_reg.zeroR in H. cbv zeta in H. do 5 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 unfold goneR. cbv zeta. rewrite H,A3,(lin3xf5_kid.over_keep _ _ A2),A1,A0. exact A.
Qed.
Theorem over_keep_all n0 z r : lin3xe9_kid.goneT n0 z r=true -> overAll n0 z r=true.
Proof.
 intro H. unfold overAll. destruct (Nat.eqb (level (S n0) mod 4) 0) eqn:E;[exact (lin3xf5_kid.gone_keep n0 z r H)|].
 unfold lin3xe9_kid.goneT in H. rewrite E in H. exact (reg_keep n0 z r H).
Qed.
Theorem over_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> overAll n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3xe9_kid.exitOf n0 z dst.
Proof.
 intros Start Nx H. unfold overAll in H. destruct (Nat.eqb (level (S n0) mod 4) 0) eqn:E.
 - exact (lin3xf5_kid.goneAll_level n0 z r src Start Nx H).
 - unfold lin3xe9_kid.exitOf. rewrite E. exact (gone_reg n0 z r src Start Nx H).
Qed.
