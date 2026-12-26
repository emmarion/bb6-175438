From L3 Require lin3e17_law.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e213_train lin3e218_limit lin3e216_room lin3e218_pair lin3e218_zero lin3e218_return lin3m2_ahalf lin3e221_loop lin3e225_return lin3e224_cross lin3e79_room lin3e225_born lin3e225_resume lin3e225_path lin3e225_five lin3e218_space lin3e226_space lin3e234_scale lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma supply_funds z n nn a v g h D B A t c b :
 even3 n<=z -> ready_pair n nn a v g h -> slack z h ->
 collisionData (qHigh (level n)) D B (childP n) A t c ->
 Z.of_nat b=(Z.of_nat (backGap n a v g h)-chargeChild (childP n) c)%Z ->
 (32*p4 z<=Z.of_nat b)%Z.
Proof.
 intros Z0 R S0' (_ & _ & _ & _ & _ & _ & C & _) E.
 pose proof (output_pos _ _ _ _ _ _ R) as V.
 destruct (exit_scale n) as (P & _ & J).
 pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 J) (Nat.le_trans _ _ _ (proj1 (later_scale n)) Z0))) as F.
 pose proof (base_range (width0 (depth n))) as T.
 pose proof (proj1 (cOv_spec (width0 (depth n)))).
 pose proof (KdU_bnd (childP n) ltac:(lia)) as K.
 pose proof (lin3e17_law.LpN_Z (childP n)) as D0.
 unfold childP in D0. rewrite <-p4_eq,!fourS in D0.
 fold (childP n) in D0.
 pose proof (lin3e38_lvk.p4_lin (depth n) ltac:(unfold childP in P;lia)) as L.
 rewrite <-p4_eq in L.
 unfold slack in S0'. unfold backGap,residue0,free0,chargeChild,lin3e218_limit.credit in E.
 unfold width0 in *. lia.
Qed.
