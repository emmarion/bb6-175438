From BusyCoq Require BB62 TM.
From L3 Require lin3ex7_c_x51_step lin3ex7_pow lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num lin3ex7_c_y03_level.
Local Open Scope nat_scope.
Theorem fold_three_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src ->
 level (S n0) mod 4=3 -> gS r=Three -> gR r=First -> gW r=Paid -> commonT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx M ES ER EW T. destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & P & SP & RP & EX & EF & Rw & Fl).
 pose proof (cap_ok z Zb0) as Zb. pose proof (Nat.le_trans _ _ _ (Nat.le_add_r _ 3) Cq3) as Cq.
 unfold rowsP in Rw. rewrite ES in SP. rewrite ER in RP. rewrite EW in Rw. cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP.
 exact (lin3ex7_c_x51_step.fold_three_first_step n0 z src _ _ _ _ _ _ Kz M Z1 Zb (proj1 SP) (proj2 SP) RP Cq Big EX EF Rw Fl Start Nx).
Qed.
End WidthS.
