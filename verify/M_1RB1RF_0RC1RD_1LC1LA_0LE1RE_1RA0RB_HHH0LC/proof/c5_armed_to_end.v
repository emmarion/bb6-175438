(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk c5_root_to_root c5_to_xv5_slot d0_to_e18_cycle e112_to_e216_room e121_to_e202_path e122_to_i44_rear
 e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e242_to_f44_endv e318_to_i23_rows e39_to_w48_pow e415_to_e415_join e445_to_i49_final
 e478_to_e478_gen e495_to_e498_short e556_to_i44_tape e623_to_w03_size e687_to_i18_cap e724_to_xv5_poly e84_to_e734_frozen ex1_to_ya1_cond
 ex6u_to_xz5_up exv_to_exv_dates f80_to_xv9_deep f80_to_zh8_top h95_to_xx3_read v06_to_x47_face x32_to_yb1_grow5 xy1_to_yb7_step xy2_to_xz1_pass
 zl4_end_to_end.
From L3 Require lin3z10_open4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c5_date28.
(* At level five the same inward plan starts with no intervening
   rows. The whole level-four interval satisfies its two size tests. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e93_sweep lin3e20_zone lin3e226_space
 lin3c5_size lin3i25_sizes lin3e218_return lin3e216_room.
Local Open Scope nat_scope.
Local Notation e := (exitSize 1).
Local Notation C := (Pnx (upperP (level 1))).
Local Notation H := (farE e C 1).
Local Notation F := (farX e C 1).
Local Opaque p4.
Lemma sizes28 : e<=H /\ (Z.of_nat (H+3)+21<=1000000)%Z /\ Z.of_nat F=1966261%Z.
Proof.
 pose proof (exit_ten 1) as E.
 destruct (farE_balance e C 1 ltac:(lia)) as (L & Bal & X & _).
 split;[exact L|]. pose proof (exit_gap 1) as Gap.
 change (rowP C 1) with T5 in Bal,X. pose proof T5_is. pose proof p0_5.
 change (level 1) with 5 in *. unfold upperP,Pnx,lin3e35_kap.PK in *. lia.
Qed.
Definition width5 p := (6990000<=Z.of_nat p<=7100000)%Z.
Theorem level5_ten :
 lin3x06_line.atTen 1 width5 lin3zl4_end.opening4.
Proof.
 destruct sizes28 as (_ & Us & Size).
 destruct (lin3zl4_end.level4_crossed (H+3) Us) as (dst & Run & End).
 assert (Prices:forall v,(1010000<=Z.of_nat v<=1100000)%Z -> lin3v17_lopen.lineTest 1 width5 v).
 { intros v V. unfold lin3v17_lopen.lineTest. cbv zeta.
   change (level 1-4) with 1. change (level 1-5) with 0. change (rowP C (S 0)) with T5.
   pose proof T5_is. unfold width5,Pnx in *. repeat split;intros;lia. }
 destruct (lin3x06_line.line_open_ten26 1 (H+3) dst _ width5 eq_refl (or_introl eq_refl) (le_n _) Prices End)
   as (c & R & w & Steps & Rest).
 exists c,R,w. exact (conj (progress_trans _ _ _ _ Run Steps) Rest).
Qed.
End lin3c5_date28.

Module lin3c5_end.
(* All three suffixes give the room required for the first pinch. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3c5_root lin3c5_date28 lin3c5_size lin3v11_rear.
Local Open Scope nat_scope.
Local Opaque T5 lin3e714_train.limit.
(* Six remaining root passes give the lower bound. Charging the upper
   row against the same 213 visits also gives the upper bound. *)
Lemma room5 qe : lin3x07_short.qeShort 1<=qe<=S (lin3x07_short.qeShort 1) ->
 lin3yb1_stepM.lineRoom 1 0 208 213 qe.
Proof.
 intros E g Pay. unfold lin3ya7_step.winOK. cbv zeta.
 change (lin3zh0_arrive.parentP (level 1) 0) with T5 in Pay|-*.
 change (level 1) with 5 in *.
 destruct sizes5 as (p & _ & V & S1 & S2 & _ & S3). pose proof short5.
 pose proof (lin3v05_end.limit_lin (upperP 5) 1000 ltac:(lia)). repeat split;lia.
Qed.
Theorem first_rear : exists dst,lin3zl4_end.opening4 -[tm]->+ dst /\ rear 2 0 dst.
Proof.
 destruct root_cover5 as (h & Br & f & Root). destruct pass5 as (fr & qe & Nf & Qe & Ex).
 refine (lin3yb1_stepM.step_ofE 1 208 0 208 h Br f 213 fr qe false _ _ eq_refl eq_refl root5
   (le_n 208) ltac:(clear;lia) (le_n 208) _ (fun E=>False_rect _ (Bool.diff_false_true E)) Ex Nf
   (fun E=>False_rect _ (Bool.diff_false_true E)) (room5 _ Qe) level5_ten _).
 { intros B B1 Eq. exact (Root B B1 Eq). }
 intros p W. unfold width5 in W. unfold lin3f49_tail.tailWidth. cbv zeta.
 change (lin3zh0_arrive.parentP (level 1) 0) with T5. change (level 1) with 5.
 pose proof T5_is. pose proof p0_5. lia.
Qed.

Theorem from_blank : exists c,c0 -[tm]->+ c /\ rear 2 0 c.
Proof.
 destruct first_rear as (c & R & At). exists c.
 exact (conj (evstep_progress_trans _ _ _ _ lin3z10_open4.blank_open4 R) At).
Qed.
End lin3c5_end.
