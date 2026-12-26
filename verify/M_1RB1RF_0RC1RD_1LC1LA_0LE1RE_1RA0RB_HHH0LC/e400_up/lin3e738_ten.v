From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e640_stop lin3e725_tag lin3e727_object lin3e732_parent lin3e734_pair lin3e734_prices lin3e735_read lin3e735_train lin3e737_ramp lin3e738_exact lin3e738_move lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e42_fast.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e725_tag lin3e734_pair.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e734_prices lin3e732_parent lin3e727_object.
Local Open Scope nat_scope.
Local Opaque lin3e731_render.Aword lin3e731_render.Bword.
From L3 Require Import lin3e737_ramp lin3e738_exact lin3e738_move lin3e735_train lin3e735_read lin3e725_tag lin3e732_parent lin3e640_stop.
Local Open Scope nat_scope.
Local Opaque runsZ scanning lin3e570_row.rowFund.
Theorem scan_ten n d r b q w R c v :
 let P:=dP d in
 atTen d r 3 v w -> exactTen d r 3 w -> lastPrices d r 3 ->
 plainRow d r -> RegA P -> (4*dM d<=4^Z.of_nat P)%Z ->
 stagedRoom b P (q+5) -> 64<=q ->
 scanning n b false P q (runsZ P w R) c ->
 exists dst,c -[tm]->* dst /\ scanning n (b+1+1) true (Pnx P) (overSlots P (q+5))
    (runsZ (Pnx P) (List.tl w) R) dst.
Proof.
 intros P (Pr & _) X [[F _] V] A G M Room Q Start.
 pose proof (proj2 (clock_keep d r 10 w R Pr)) as E. fold P in E. rewrite E in Start.
 destruct (original_prices d r 10 A ltac:(lia) (marker_room d G M) (V 9 ltac:(lia))) as [L T].
 change (10/2) with 5 in L.
 pose proof Room as ([B _] & Size & _ & U).
 destruct (scan_marks n b false P q _ _ c B Size Q ltac:(rewrite L;lia) T Start)
    as (mid & Run & Ready).
 rewrite L in Ready.
 assert (Pay:paidWindow d r 3).
 { apply paid_window;[exact A|exact M|]. intros i I. destruct (lt_dec i 7);[apply F|apply V];lia. }
 destruct (sweep_exact n d r b (q+5) w _ mid X G (proj1 (proj2 A)) Pay Room Ready) as (dst & Path & End).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Path) End).
Qed.
