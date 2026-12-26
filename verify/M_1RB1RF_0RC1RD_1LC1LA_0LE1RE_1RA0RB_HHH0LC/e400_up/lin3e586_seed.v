From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e572_step lin3e565_seed lin3e565_tail lin3e267_class lin3e41_fin lin3e566_law lin3e572_real lin3e572_depth lin3e579_capital lin3e578_four lin3e573_guard lin3e573_third lin3e568_cut lin3e550_first lin3e576_lower lin3e437_six lin3e554_source lin3e586_orbit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma third_total k x y :
 60<=k -> firstPrice k x -> firstThird k x y -> cash (thirdData k x)=thirdBase k.
Proof.
 intros K X Y. assert (H:0<thirdLength x) by (pose proof (proj1 (proj2 Y));lia).
 change (vL (lamT 2) (kapT k 2) (nextBase (secondD k) (initialUpper k))=thirdBase k).
 rewrite (actual_third k x K X),<-(third_formula k x 0 K X H), (third_mass k x 0 K X H).
 unfold thirdPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma first_rep k x y :
 60<=k -> firstPrice k x -> firstThird k x y ->
 represents (firstAccount k) (fourthData k y).
Proof.
 intros K X Y. unfold represents. cbv beta iota zeta delta [sizeR scaleR offsetR totalR firstAccount fourthData desc d5K descriptor dP dlam dkap]. do 3 (split;[reflexivity|]).
 pose proof (third_link k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (U:1<=limit (fourthData k y)).
 { change (1<=thirdLength y). pose proof (proj1 (third_interval k x y K X Y)).
   pose proof (proj2 (third_tail y ltac:(lia))) as B. unfold thirdDate in B. lia. }
 pose proof (linked_cash _ _ _ T U) as E. rewrite (third_total k x y K X Y) in E.
 cbv beta iota zeta delta [thirdData fourthData desc dP dlam d4K] in E. exact (eq_sym E).
Qed.
