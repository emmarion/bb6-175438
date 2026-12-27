(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From L3 Require Import e210_to_e221_start e213_to_e220_choice e213_to_e221_partial e221_to_e613_wide e227_to_e335_child e229_to_e233_mark
 e229_to_e302_slope e229_to_e549_four e36_to_e78_old e51_to_e111_item e74_to_e196_spill e77_to_perf_ta e89_to_e701_range m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e225_five.
Import lin3e218_pair lin3e218_return lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition backGap n a v g h := residue0 (depth n) (outputV n a v g) h.
Lemma far_funds n nn a v g h : ready_pair n nn a v g h ->
 (196*p4 (depth n)<=Z.of_nat (backGap n a v g h))%Z.
Proof.
 intro H. destruct (pair_return n nn a v 0inf g h 0inf H)
   as (rho & k & _ & (R & _) & _). exact R.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK depth lin3e137_cnt.cntA lin3e78_old.chk lin3e92_inv.remT.
End lin3e225_five.

Module lin3e239_restart.
Import lin3e227_relay lin3e228_loop lin3e228_two lin3e229_test lin3e221_start lin3e227_first lin3e228_five lin3e229_five lin3e229_window
 lin3e229_trails lin3e231_known lin3e232_guards lin3e232_contact lin3e232_short String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 Loop lin3e228_free.Aligned balanceAt passesU lin3e230_fire.third twoTurns lin3e229_facts.fits
 lin3e229_facts.highLast placedL.
Lemma guards56 L y b Rt c40 :
 reserve 1 y b Rt ->
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 ->
 let st:=twoTurns 5 25 4 (placedL 5 17 2 y) in
 passesU 5 3 (balanceAt 5 41 8) st /\ tooShort 5 st.
Proof.
 intros Reserve I st.
 destruct (two_turns 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 2
    room56 window40 (le_n _) ltac:(change (1<=34);lia) Logic.I I)
   as (_ & _ & c48 & c56 & X & Y & A & B).
 destruct (three_trails 5 3 25 4 2 (placedL 5 17 2 y) ltac:(lia) four_lifts Logic.I
   window40_long (le_n _) ltac:(change (2<=34);lia) (proj1 I) (proj1 A) (proj1 B)) as (H & F).
 destruct (train_guards 1 y (balanceAt 5 17 2) 25 4 2 (proj1 Reserve) ready17
    window40_long (le_n _) (proj1 I) (proj1 A) (proj1 B)) as (U & S0a & D).
 exact (conj H S0a).
Qed.
End lin3e239_restart.

Module lin3e353_cells.
Import lin3r_round lin3b1_jump lin3e51_wakef lin3e98_frz0 lin3e106_cons lin3m2_ahalf lin3k_phi.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma overflow_cells p : 1<=p ->
 enc (dg (blk (S p) (Lp (S p) - 1)) ++ [0]) = T1 :: fzr p.
Proof.
 intro Hp. pose proof (fzr_eq p) as E. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5.
 unfold phiO in E.
 replace (2 * Lp p - 1 =? 0) with false in E by (symmetry; apply Nat.eqb_neq; lia).
 replace (2 * Lp p - 1 <=? Lp p) with false in E by (symmetry; apply Nat.leb_gt; lia).
 replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) in E by lia.
 cbn [enc dt repeat app] in E. injection E as E.
 cbn [Lp]. rewrite (lin3k_phi.blkS_A p (4 * Lp p + 1 - 1)) by lia.
 replace (4 * Lp p + 1 - 1 - 3 * Lp p - 2) with (Lp p - 2) by lia.
 cbn [dg pdig app enc dt repeat]. rewrite E. reflexivity.
Qed.
Lemma whole_cells p : 1<=p ->
 rl (enc (phiE (S p) 0))+cOv (S p)+Nfz p=8*Lp p+4*p+20.
Proof.
 intro H.
 pose proof (proj2 (cOv_spec (S p))) as O. apply roundT_cells in O.
 change (rl (enc (phiE (S p) 0))+0+cOv (S p)=
    6+rl (enc (dg (blk (S p) (Lp (S p)-1))++[0]))+0+3) in O.
 rewrite (overflow_cells _ H) in O. pose proof (rl_fz p). lia.
Qed.
End lin3e353_cells.
