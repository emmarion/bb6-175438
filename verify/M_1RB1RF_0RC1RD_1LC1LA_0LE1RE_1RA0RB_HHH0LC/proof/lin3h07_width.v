From L3 Require Import e12_to_e17_bval e197_to_e213_contact e213_to_e221_partial e224_to_e483_uniform e30_to_e40_chk e74_to_e196_spill e84_to_zq_form
 m1_to_m2_reent.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e213_train lin3e93_sweep.
Import lin3e17_law lin3e79_room lin3e216_room lin3e213_contact lin3e38_lvk lin3e213_train lin3e218_space lin3e218_limit lin3e218_zero lin3m2_ahalf
 lin3e218_return lin3e225_path lin3e225_resume lin3e226_space lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma exit_funds3 n V h c b :
 (0<=V)%Z -> lin3e218_space.slack (exitSize n) h -> c<=4 ->
 Z.of_nat b=(Z.of_nat (residue0 (lin3e218_return.depth n) V h)-chargeChild (childP n) c)%Z ->
 (Z.of_nat h-224*p4 (exitSize n)<=Z.of_nat b)%Z.
Proof.
 intros Vp S0' C E.
 destruct (exit_scale n) as (P & _ & J).
 pose proof (compare_p4 _ _ (proj1 J)) as F.
 pose proof (base_range (width0 (lin3e218_return.depth n))) as T.
 pose proof (proj1 (cOv_spec (width0 (lin3e218_return.depth n)))).
 pose proof (KdU_bnd (childP n) ltac:(lia)) as K.
 pose proof (lin3e17_law.LpN_Z (childP n)) as D0.
 unfold childP in D0. rewrite <-p4_eq,!fourS in D0.
 fold (childP n) in D0.
 pose proof (lin3e38_lvk.p4_lin (lin3e218_return.depth n) ltac:(unfold childP in P;lia)) as L.
 rewrite <-p4_eq in L.
 unfold lin3e218_space.slack in S0'. unfold residue0,free0,chargeChild,lin3e218_limit.credit in E.
 unfold width0 in *. lia.
Qed.
