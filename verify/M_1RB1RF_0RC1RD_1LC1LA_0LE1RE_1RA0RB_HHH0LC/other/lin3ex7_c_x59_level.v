From BusyCoq Require BB62 TM.
From L3 Require lin3ex7_c_x59_two lin3ex7_pow lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num lin3ex7_c_y03_level lin3ex7_c_w48_fast.
Local Open Scope nat_scope.
Definition kindT2 (r:RegLevel) : bool := match gS r,gR r,gW r with Two,First,Odd2 => true | _,_,_ => false end.
Definition regT2 (n0 z:nat) (r:RegLevel) : bool := modT (level (S n0)) 2 &&& kindT2 r &&& commonT n0 z r.
Theorem two_low_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> regT2 n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold regT2 in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (M & B). apply Nat.eqb_eq in M.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 unfold kindT2 in B. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);cbv beta iota in B;try discriminate B. cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP.
 exact (lin3ex7_c_x59_two.pinch_two_low_step n0 z src _ _ _ _ _ _ Kz M Z1 (cap_ok z Zb) (proj1 SP) (proj2 SP) RP Cq Big EX EF (proj1 Rw) (proj2 Rw) Fl Start Nx).
Qed.
End WidthS.
