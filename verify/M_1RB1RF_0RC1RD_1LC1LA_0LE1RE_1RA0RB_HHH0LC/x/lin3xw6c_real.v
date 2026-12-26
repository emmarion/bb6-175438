From L3 Require lin3xv1_cover lin3xw6c_cover lin3y03_num lin3xv3_lsite lin3e699_pin lin3e699_guard lin3e83_law lin3e92_crossz lin3e787_stop.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3e257_measured.
Local Open Scope nat_scope.
(* lin3xw6c_real: stop_cover8 at two REAL levels of its own routes, 118 (pinch, 118 mod 4 = 2) and 143 (fold, 143 mod 4 = 3): the CrossFour stop test (lin3y03_num.stopT; numerals of lin3x64_l118, lin3x89_l143)
   makes every gap left false, and the cover gives StopAt.  (232 and 256 of lin3xw6b_real are child levels: not in the range of this cover.) *)
Local Notation gapsFalse n := (~lin3xv1_cover.GAP_two (level n) /\ ~lin3xv1_cover.GAP_merge_four (level n) /\ ~lin3xv1_cover.GAP_merge_four_odd (level n) /\ ~lin3xv1_cover.GAP_rest n).
Lemma four_false n Q : 7<=level n -> lin3y03_num.stopT (level n) lin3y03_num.Four Q=true -> gapsFalse n.
Proof.
 intros K T. pose proof (lin3y03_num.stop_ok _ _ Q K T) as (_ & St & _).
 destruct (lin3xv3_lsite.four_mode _ _ St) as (A & B). apply lin3xw6c_cover.all_false;lia.
Qed.
Lemma four_real n0 z Q : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> lin3y03_num.stopT (level (S n0)) lin3y03_num.Four Q=true -> lin3xv1_cover.StopAt (S n0) z.
Proof.
 intros Kz Z1 Rt T. pose proof (four_false (S n0) Q ltac:(lia) T) as (A & B & C & D).
 assert (P64:(64<=lin3e83_law.pK (level (S n0)))%Z) by (pose proof (lin3e92_crossz.pK_big (level (S n0)) ltac:(lia));lia).
 pose proof (lin3xw6c_cover.stop_cover8 n0 z Kz Z1 P64 Rt) as G. cbv zeta in G. tauto.
Qed.
Definition Q118 := 23522593158756951262822025183707131283958339919136791988803291860354905%Z.
Definition Q143 := 26484085446141396041462316749949637992534392013886273917357899570837551263283056811867%Z.
Lemma test118 : lin3y03_num.stopT 118 lin3y03_num.Four Q118=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma test143 : lin3y03_num.stopT 143 lin3y03_num.Four Q143=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma gaps_false_118 : gapsFalse 114.
Proof. exact (four_false 114 Q118 ltac:(unfold level;lia) test118). Qed.
Lemma gaps_false_143 : gapsFalse 139.
Proof. exact (four_false 139 Q143 ltac:(unfold level;lia) test143). Qed.
Theorem stop_118 : lin3xv1_cover.StopAt 114 111.
Proof. exact (four_real 113 111 Q118 eq_refl ltac:(lia) (or_introl eq_refl) test118). Qed.
Theorem stop_143 : lin3xv1_cover.StopAt 139 136.
Proof. exact (four_real 138 136 Q143 eq_refl ltac:(lia) (or_intror eq_refl) test143). Qed.
