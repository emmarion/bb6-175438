(* lin3xe3_line: a child level over a MISSING root contact (LEAN2 band, root date 3 mod 4), no tape hypothesis left: lin3xe4's m_line with root_lean2 and bottom_lean2. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3r_rules.
From L3 Require lin3b2_rle lin3e221_loop lin3e671_law lin3e223_place lin3f10_guard lin3xe4_kid lin3xe4_miss lin3xe4_head lin3xe4_child lin3xe4_site lin3x32_frame lin3i22_rear lin3v05_end lin3xe3_root lin3xe3_bottom.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e223_place.upperP lin3x05_guard.contact lin3xe3_root.lean2Bottom.
Theorem root_law n : let k:=lin3e221_loop.level n in
 7<=k -> lin3e671_law.rootDate k mod 4=3 -> lin3xe4_miss.missBand k -> lin3xe4_child.rootLaw (lin3xe3_root.lean2Bottom k) n.
Proof. intros k K M B U c A. exact (lin3xe3_root.root_lean2 n U c K M B A). Qed.
Theorem bottom_law k : 7<=k -> lin3e671_law.rootDate k mod 4=3 -> lin3xe4_miss.missBand k ->
 lin3xe4_head.bottomLaw (lin3xe3_root.lean2Bottom k) k (6*lin3e223_place.upperP k+18).
Proof.
 intros K M B U y e Y Lim F.
 exact (lin3xe3_bottom.bottom_lean2 k U 19 y e K M B ltac:(unfold lin3f10_guard.rOK;lia) Y Lim F).
Qed.
Theorem lean2_line (n0 z:nat) (r:RegLevel) (src:Q*tape) :
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> lin3xe4_kid.kidM n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H.
 exact (lin3xe4_kid.m_line n0 z r _ _ src (root_law (S n0)) (bottom_law _) (le_n _) Start Nx H).
Qed.
