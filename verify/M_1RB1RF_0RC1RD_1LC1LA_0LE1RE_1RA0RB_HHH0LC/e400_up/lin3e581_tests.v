From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e573_order lin3e570_row lin3e579_age lin3e573_scan lin3e573_land lin3e42_fast lin3e579_late lin3e579_speed lin3e579_tower lin3e267_class lin3e35_kap lin3e38_lvl lin3e581_range lin3e581_paid.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fundedTests d r m :=
 priceRange d r m /\
 (forall u,u<=maxAge m -> individualTests d r u) /\
 (forall l,l<=S m -> accepts (dP d) (hitAt d r (1+4*l))).
Definition earlyOnly d r m s h j :=
 (forall u,u<=maxAge m -> s*(u-u/2)<S h -> individualTests d r u) /\
 (forall l,l<=S m -> s*(1+2*l)<S j -> accepts (dP d) (hitAt d r (1+4*l))).
Theorem funded_iff k i cl h a b w r m :
 let d:=descriptor k i cl h a b w in
 let j:=childH k i in
 6<=k -> 2<=i -> j<=PL k 2 -> 2*S h<=PbK k -> 2*S j<=PbK k -> LvD d -> RegA (dP d) ->
 (0<=capital d r)%Z ->
 (fundedTests d r m <-> priceRange d r m /\ earlyOnly d r m (speed (S i)) h j).
Proof.
 intros d j K I0 U0 H J D R B. split.
 - intros (P & A & F). exact (conj P (conj (fun u U _=>A u U) (fun l L _=>F l L))).
 - intros (P & A & F).
   assert (T:forall u,u<=maxAge m -> individualTests d r u).
   { intros u U. destruct (lt_dec (speed (S i)*(u-u/2)) (S h)) as [L|L];[exact (A u U L)|].
     exact (aligned_tests d r m u D eq_refl R B P U
        (generated_alignment k i cl h a b w r u ltac:(lia) H D ltac:(lia))). }
   split;[exact P|]. split;[exact T|].
   intros l L. destruct (lt_dec (speed (S i)*(1+2*l)) (S j)) as [Y|Y];[exact (F l L Y)|].
   assert (Fund:forall v,S (1+4*l)<=v<=1+4*l+3 -> rowFund d r v).
   { intros v U. assert (V:v<=maxAge m) by (unfold maxAge;lia).
     exact (fund_range d r m v D R B P V (T v V)). }
   exists j,j,0. apply (paid_hit k i cl h a b w r (1+4*l) K I0 J U0 D
     (Fund (S (1+4*l)) ltac:(lia)) (Fund (S (S (1+4*l))) ltac:(lia)) (proj1 (row_hit d r _ R B Fund))).
   replace (S (1+4*l)-S (1+4*l)/2) with (1+2*l) by
       (pose proof (Nat.div_mod (S (1+4*l)) 2 ltac:(lia));
        pose proof (Nat.mod_upper_bound (S (1+4*l)) 2 ltac:(lia));lia). lia.
Qed.
Theorem mature_tests k i cl h a b w r m :
 let d:=descriptor k i cl h a b w in let j:=childH k i in
 6<=k -> 2<=i -> j<=PL k 2 -> 2*S h<=PbK k -> 2*S j<=PbK k ->
 LvD d -> RegA (dP d) -> (0<=capital d r)%Z ->
 enoughAge d r 0 -> S j<=speed (S i) ->
 (fundedTests d r m <-> priceRange d r m).
Proof.
 intros d j K I0 U H J D R B F A.
 unfold d. rewrite (funded_iff k i cl h a b w r m K I0 U H J D R B).
 split;[intros [Y _];exact Y|]. intro Y. split;[exact Y|]. split.
 - intros u S0 _. apply (aligned_tests d r m u D eq_refl R B Y S0).
   apply (proj2 (youngest d r u D (generated_class k i cl h a b w ltac:(lia) H))).
   exact (age_grows _ _ _ _ (Nat.le_0_l _) F).
 - intros l _ V0. pose proof (Nat.mul_le_mono_l 1 (1+2*l) (speed (S i)) ltac:(lia)). lia.
Qed.
