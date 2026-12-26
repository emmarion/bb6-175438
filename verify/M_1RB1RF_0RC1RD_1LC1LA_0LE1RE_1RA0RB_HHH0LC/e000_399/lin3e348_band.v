From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e38_lvk lin3e233_middle lin3e292_room lin3e292_end lin3e292_choose lin3e292_sweep lin3e292_return.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e116_abs lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma short_ceiling q p I :
 separation q p -> lin3e233_middle.middle q I ->
 trv p (creditAt false q p I)<=10*p4 (p+q).
Proof.
 intros A B. pose proof (four_pos p) as F.
 assert (D:4<=p4 q) by (exact (compare_p4 1 q ltac:(destruct A;lia))).
 assert (H:creditAt false q p I+2<=10*p4 q).
 { destruct B. cbn [creditAt]. lia. }
 pose proof (trv_formula p (creditAt false q p I)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ F) H) as U.
 rewrite p4plus. nia.
Qed.
Local Opaque p4.
Lemma short_band q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 268*p4 (p+q)<=backValue false q p I B<=460*p4 (p+q).
Proof.
 intros A M H. pose proof (short_ceiling _ _ _ A M) as U.
 destruct (train_ready false _ _ _ A M) as (K & G & _).
 pose proof (proj2 (train_lower _ _ _ K G)) as T.
 change (p4 (p+S q)<=4*trv p (creditAt false q p I)) in T.
 rewrite Nat.add_succ_r,fourS in T.
 pose proof (compare_p4 q (p+q) ltac:(lia)) as C.
 pose proof (compare_p4 p (p+q) ltac:(lia)) as D.
 pose proof (p4_Lp p) as E. rewrite fourS in E.
 destruct A as [L J].
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as X. rewrite <-p4_eq in X.
 unfold backValue,score,sizeAt,totalLen,exitValue,heightAt,extent,widthAt.
 cbv iota. rewrite !Nat2Z.inj_add.
 replace (S (2+(p+S q))) with (S (S (S (S (p+q))))) by lia.
 rewrite !fourS. lia.
Qed.
Lemma short_mod q p I B :
 (backValue false q p I B-2) mod 4=Z.of_nat B mod 4.
Proof.
 unfold backValue,score,sizeAt,totalLen,exitValue,heightAt,extent,widthAt.
 cbv iota. rewrite fourS. lia.
Qed.
