From L3 Require lin3e227_upper lin3e257_measured lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e41_tow lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin lin3e697_bound lin3e697_mass lin3e83_law lin3i09_toll lin3i20_start.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e227_upper lin3e257_measured lin3e309_factors lin3e504_hist lin3e555_order lin3e669_origin lin3e697_bound lin3e573_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate Z.pow.
From L3 Require Import lin3e697_mass lin3i09_toll lin3i20_start.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow lin3e573_order.valueAt.
Theorem toll_sharp k C m : (7<=k)%nat -> 64<=pK k -> (m<=C)%nat -> 0<=gainAt lam2 C m ->
 2^73*base_power k<=gainAt lam2 C m*(cL20*4096*Yq k 20 5) ->
 tollL (dP (lowD k 3))<=valueAt (lowD k 3) (due k 0%nat) C m.
Proof.
 intros K P J A B. destruct (bottom_ready k K) as [V R].
 pose proof (spec_mark k (k+5) (c2K k) (kap2K k) (lo2K k) (M2K k) false
   (k+5) (D02K k) (k+5) (k+6) 3 (due k 0%nat) C m (proj1 V) R J) as Q.
 apply Q. rewrite <-initial_eq.
 exact (Z.le_trans _ _ _ (full_cost k K) (mark_sharp k _ ltac:(lia) P A B)).
Qed.
