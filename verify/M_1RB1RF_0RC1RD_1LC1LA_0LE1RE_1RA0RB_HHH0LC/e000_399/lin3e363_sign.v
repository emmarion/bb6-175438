From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e115_entry lin3e92_inv lin3e361_train lin3e362_room lin3e362_gate lin3e360_head lin3e220_choice lin3e38_lvk lin3e363_upper lin3e363_lower lin3e363_gap lin3e222_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem falls_short ka a c g :
 (3<=ka)%nat -> (5<=i0K ka)%nat -> can_enter ka a -> exceeds ka a ->
 birth_cost (P0K ka) c -> Z.of_nat g=creditA ka 4 a c ->
 short_space (PK ka) g ->
 let i:=i8K ka a in let w:=rear10 ka a g in
 100*p4 (PK ka)<=signedM ka i 3 w /\ 0<childTest ka i 3 w.
Proof.
 intros H J C E B G S1 i w. set (q:=PK ka) in *.
 pose proof (birth_upper ka 4 c a H J B) as L.
 pose proof (charge_floor ka i H) as T. fold q in T.
 pose proof (positive_price ka a H C) as P.
 pose proof (return_upper q g S1) as U.
 pose proof (lin3e38_lvk.p4_lin q ltac:(destruct S1;lia)) as X. rewrite <-p4_eq in X.
 assert (D:Z.of_nat g+5*Z.of_nat q+12+10<=remT ka i 3).
 { unfold exceeds in E. fold i q in E. lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*p4 q) ltac:(lia) D) as K.
 rewrite Z.mul_add_distr_l in K.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*p4 q) ltac:(lia)
   (ltac:(lia):10<=remT ka i 3)) as L0.
 pose proof (Z.mul_nonneg_nonneg (p4 q) (p4 q) ltac:(lia) ltac:(lia)) as N.
 assert (Y:100*p4 q<=signedM ka i 3 w).
 { unfold signedM,w,rear10. fold q. pose proof (proj1 (proj2 S1)). lia. }
 split;[exact Y|]. rewrite child_short in Y by exact H. fold q in Y. destruct S1. lia.
Qed.
