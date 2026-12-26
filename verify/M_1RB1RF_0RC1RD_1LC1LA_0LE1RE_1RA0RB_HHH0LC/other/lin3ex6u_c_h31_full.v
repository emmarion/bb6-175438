From L3 Require lin3ex6u_c_h24_two lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e27_geo lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Lemma mass_le ka c1 c2 b d : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> @rootLimit true ka 40 ->
 mass ka c1 b -> mass ka c2 d -> c1<=c2 -> b<=d.
Proof.
 intros K S2 H A B O. pose proof (@lin3ex6u_c_h24_two.mass_sign true ka K S2 H) as Ms. pose proof lam3_four as L4.
 unfold massAt in A,B. unfold vL in A at 1. unfold vL in B at 1.
 match type of Ms with 0<= ?f0 * ?m0 => revert A B Ms L4;generalize lam3;generalize (kap3K ka);generalize m0;generalize f0 end.
 intros f m k l A B Ms L.
 assert (X:0<=(c2-c1)*(f*m)) by (apply Z.mul_nonneg_nonneg;[lia|exact Ms]).
 apply (Z.mul_le_mono_pos_l _ _ (l-1));[lia|].
 replace ((l-1)*d) with ((l-1)*d+k-k) by ring. rewrite B.
 replace ((l-1)*b) with ((l-1)*b+k-k) by ring. rewrite A.
 apply Z.le_0_sub. match goal with |- 0 <= ?e0 => replace e0 with ((c2-c1)*(f*m)) by ring end. exact X.
Qed.
