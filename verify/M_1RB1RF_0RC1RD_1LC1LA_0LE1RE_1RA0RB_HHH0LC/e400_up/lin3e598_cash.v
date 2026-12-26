From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e572_step lin3e565_seed lin3e565_tail lin3e267_class lin3e566_law lin3e572_real lin3e572_depth lin3e579_capital lin3e578_four lin3e573_guard lin3e550_first lin3e586_orbit lin3e597_cut lin3e597_bound lin3e597_link lin3e597_fund lin3e597_mass lin3e550_early lin3e92_crossz lin3e83_law lin3e41_fin lin3e437_six lin3e554_source.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma regular_span k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y -> 9<=thirdLength y.
Proof.
 intros K X Y. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as C.
 pose proof (minimum_regular k x y ltac:(lia) X Y) as A.
 assert (L:300<x).
 { apply (proj1 (X 300)). apply safe_second;[lia|].
   pose proof (uK_l k ltac:(lia)) as Z0. unfold uK in Z0. rewrite pK_l.
   assert (G:(140000+6*Z.of_nat k<=23*4^Z.of_nat k)%Z).
   { clear - K. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia. }
 pose proof (third_tail y ltac:(lia)) as T. unfold thirdDate in T. lia.
Qed.
Lemma total_four k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y -> cash (thirdData k x)=thirdBase k.
Proof.
 intros K X Y. assert (H:0<thirdLength x) by (pose proof (proj1 (proj2 Y));pose proof (proj1 Y);lia).
 change (vL (lamT 2) (kapT k 2) (nextBase (secondD k) (initialUpper k))=thirdBase k).
 rewrite (start_regular k x ltac:(lia) X),<-(formula_regular k x 0 ltac:(lia) X H), (mass_regular k x 0 ltac:(lia) X H).
 unfold thirdPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma fourth_account k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 represents (firstAccount k) (fourthData k y).
Proof.
 intros K X Y. unfold represents. cbv beta iota zeta delta [sizeR scaleR offsetR totalR firstAccount fourthData desc d5K descriptor dP dlam dkap]. do 3 (split;[reflexivity|]).
 pose proof (regular_third_link k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (U:1<=limit (fourthData k y)).
 { change (1<=thirdLength y). pose proof (regular_span k x y K X Y). lia. }
 pose proof (linked_cash _ _ _ T U) as E. rewrite (total_four k x y K X Y) in E.
 cbv beta iota zeta delta [thirdData fourthData desc dP dlam d4K] in E. exact (eq_sym E).
Qed.
