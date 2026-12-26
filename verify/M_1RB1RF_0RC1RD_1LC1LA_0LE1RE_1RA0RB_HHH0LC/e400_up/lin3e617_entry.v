From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e227_start lin3e525_depth lin3e540_entry lin3e548_count lin3e584_plan lin3e597_height lin3e599_stop lin3e605_dispatch lin3e606_gate lin3e606_run lin3e607_prefix lin3e612_entry lin3e614_cap lin3e615_cross lin3e615_edit lin3e615_plan lin3e616_tests lin3e617_restart lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e525_depth lin3e540_entry lin3e548_count lin3e584_plan lin3e597_height lin3e599_stop lin3e91_chain lin3e93_sweep lin3e615_plan lin3e615_cross lin3e607_prefix lin3e606_gate lin3e605_dispatch lin3e606_run lin3e614_cap lin3e612_entry lin3e615_edit lin3e227_start.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque requestDate contactHeight altitude p4 lin3e615_top.testsAt.
From L3 Require Import lin3e616_tests lin3e617_restart.
Local Open Scope nat_scope.
Theorem paid_entry n bare q gd rho src :
 let k:=level n in
 LevelInv n bare q gd rho src -> inRange k bare q gd ->
 exists dst,src -[tm]->+ dst /\ paidMerge n bare q rho dst.
Proof.
 intros k A (H & Cap & Size).
 assert (K:7<=k) by (pose proof (proj1 A);unfold k,level;lia).
 destruct (marked_opening _ _ _ _ _ _ A) as (f & j & c & L & M & P & Seed).
 destruct (linked_plan n bare q f j c K Seed H (tests_unconditional k K)) as (X & z & w & T & V & G).
 pose proof (proj2 (ceiling_count n requestDate (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K) X)) as Room.
 set (p:=contactHeight k) in *. set (e:=altitude k 1) in *.
 destruct (marked_run n (Fb1R (S n)) bare q f 0 requestDate true (firstHeight k) (zStart k j)
    true p z c (fun _=>earlier_room n (0+requestDate-1) (S requestDate) ltac:(lia) Room) H T (proj2 Seed))
    as (b & s & Bound & Digit & Run & Money).
 assert (Top:(Z.of_nat b<=p4 (e-3))%Z) by
    exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) (Nat.le_trans _ _ _ Bound L)) Cap).
 destruct (keep_plan n bare q b requestDate p z e w s
    (earlier_room n _ _ (Nat.le_succ_diag_r _) Room) (room_child _ _ _ H) Size Top H Money V)
    as (R & v & last & F & B & Path & Free).
 pose proof (G v (credit_level k bare q v H B)) as Saved.
 rewrite Digit,M in F.
 destruct (paid_restart n bare q rho R (paidRows v w) v last K Free F Saved)
    as (dst & Step & U).
 exists dst. split;[|exact U].
 exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Run)
    (progress_trans _ _ _ _ Path Step)).
Qed.
