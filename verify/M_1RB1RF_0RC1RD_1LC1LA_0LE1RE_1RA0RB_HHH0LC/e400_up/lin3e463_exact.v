From BusyCoq Require Individual62 TM.
From L3 Require lin3e108_l1s lin3e221_loop lin3e338_segment lin3e447_gate lin3e447_six lin3e447_space lin3e450_input lin3e450_six lin3e451_plan lin3e451_six lin3e453_join lin3e454_base lin3e454_short lin3e457_open lin3e459_word lin3e460_exact lin3e462_plan lin3e462_span lin3e463_origin lin3e463_second lin3e463_tail lin3e91_chain lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e450_input lin3e450_six lin3e451_plan lin3e451_six lin3e454_base lin3e454_short lin3e453_join lin3e91_chain lin3e457_open lin3e459_word lin3e447_gate lin3e447_six lin3e447_space lin3e463_origin lin3e463_second lin3e463_tail lin3e462_plan lin3e462_span lin3e338_segment lin3e460_exact.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ledger6 base R := SectionR rows6 R base.
Theorem stored_word6 base src : saved6 base src ->
 exists dst, src -[tm]->+ dst /\ recorded (ledger6 base) 2 false bottomSix 24 823 3488 6974 1742 dst.
Proof.
 intro H0. destruct (stack_span6 base src H0) as (c & H & R).
 destruct (ready_line 823 ltac:(lia)) as [B G].
 destruct (space6 823 (le_n _)) as [U F].
 destruct (record_second (ledger6 base) 2 false bottomSix 3 24 823 prefix6 (stack6 base) c
     ltac:(lia) B G U F at825 (close_stack6 base) R)
   as (mid & dst & P & T & J & E).
 exists dst. exact (conj (progress_trans _ _ _ _ H (progress_trans _ _ _ _ P J)) E).
Qed.
Local Opaque Fb1R six_plan TrL lin3e451_pairs.residual bottomSix.
Theorem stored_pinch6 base src : saved6 base src ->
 exists dst Rt R, ledger6 base R /\ old6 Rt place6 R /\ src -[tm]->+ dst /\
 TailZero 3 (Fb1R 3) 7839 4 frontGap (runsL 6 emitted6 Rt) dst.
Proof.
 intro H0. destruct (stored_word6 base src H0) as (c & P & H).
 pose proof (record_tail (ledger6 base) 2 false bottomSix 24 823 3488 6974 1742 c 7840 6971 six_plan 434 2
    fits_tail6 ltac:(split;apply Nat.leb_le;vm_compute;reflexivity) eq_refl ltac:(lia) valid825 inside6974
    ltac:(apply Nat.leb_le;vm_compute;reflexivity) (proj1 six_length) eq_refl tail_size6 six_exp six_trl H)
   as T.
 rewrite (proj2 six_length) in T.
 destruct T as (st & Rt & R & Near & Old & Pay & Run & End).
 change (level 2) with 6 in Old,Pay. rewrite chosen6 in Old,Pay.
 rewrite <-bottom_is_six in End.
 destruct (pinch6 (Fb1R 3) frontGap emitted6 Rt st End) as (dst & M & Out).
 exists dst,Rt,R. split;[exact Near|]. split;[exact (conj Old Pay)|]. split;[|exact Out].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Run M)).
Qed.
