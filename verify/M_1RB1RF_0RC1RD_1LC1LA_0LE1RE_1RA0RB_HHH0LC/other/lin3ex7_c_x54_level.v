From BusyCoq Require BB62 TM.
From L3 Require lin3ex7_c_x54_wide lin3ex7_pow lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num lin3ex7_c_y03_level lin3ex7_c_w48_fast.
Local Open Scope nat_scope.
Definition kindT1 (r:RegLevel) : bool := match gS r,gR r,gW r with Wide,Low,Paid => (gC r mod 4=?1)%Z | _,_,_ => false end.
Definition regT1 (n0 z:nat) (r:RegLevel) : bool := modT (level (S n0)) 2 &&& kindT1 r &&& commonT n0 z r.
Theorem wide_one_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> regT1 n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold regT1 in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (M & B). apply Nat.eqb_eq in M.
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb) & (V & _) & P & SP & RP & EX & EF & Rw & Fl).
 unfold kindT1 in B. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);cbv beta iota in B;try discriminate B. cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP.
 exact (lin3ex7_c_x54_wide.occ_wide_one n0 z src _ _ _ _ _ _ Kz M Z1 (cap_ok z Zb) SP (mod_date _ r 1 V B) RP P EX EF Rw Fl Start Nx).
Qed.
End WidthS.
