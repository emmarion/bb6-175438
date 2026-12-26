From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e213_train lin3e233_mark lin3e233_middle lin3e233_train lin3e366_train lin3e402_end lin3b1_jump lin3t_round lin3e401_first lin3e402_gate lin3e402_finish lin3e116_abs lin3e214_end lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 bres.
Lemma cross_top q x I b : scales3 q x -> lin3e233_middle.middle q I ->
 4*(valueD x I-Z.of_nat b)<=3*p4 (S (sizeD q x))+608.
Proof.
 intros A B. pose proof (train3_range _ _ _ A B) as (_ & _ & H).
 unfold valueD,sizeD. change (3+z3 q x)%nat with (S (S (S (z3 q x)))).
 rewrite !fourS. lia.
Qed.
Lemma pair_top z p J :
 (10<=p)%nat -> 4*J<=3*p4 (S z)+608 -> bres J<>1%nat ->
 pairV z p J+2<=3*p4 (S z).
Proof.
 intros P C M. pose proof (scale_square p P).
 assert (L:1000<=p4 p) by nia.
 unfold pairV,firstV,priceV. cbv zeta. rewrite !fourS in *.
 destruct (bres J) as [|[|[|r]]];cbn [Nat.eqb];lia.
Qed.
Lemma tail_top z p J :
 (10<=p)%nat -> 4*J<=3*p4 (S z)+608 -> bres J<>1%nat ->
 trv p (pairV z p J)<=3*p4 (p+S z).
Proof.
 intros P C M. pose proof (pair_top _ _ _ P C M) as H.
 pose proof (trv_formula p (pairV z p J)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) (Z.lt_le_incl _ _ (four_pos p)) H).
 rewrite p4plus. nia.
Qed.
Lemma freeze_price y t l B dst : (10<=y)%nat -> t<=3*p4 y ->
 outcome false y t l B dst ->
 exists X,dst=frozen y l X /\ 2<=Z.of_nat X /\ p4 (S y)<=Z.of_nat X-1.
Proof.
 intros H T (X & E & Pay). exists X. split;[exact E|].
 pose proof (scale_square y H). unfold evenEnd in Pay.
 change (tlen tE) with 0%nat in Pay. rewrite fourS. split;nia.
Qed.
